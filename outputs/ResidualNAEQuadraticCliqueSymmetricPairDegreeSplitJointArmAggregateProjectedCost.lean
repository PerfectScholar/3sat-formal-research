import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregatePeelWithNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

abbrev CliqueProjection := List Nat×Nat×Int

def cliqueProjectFactor (b : CliqueFactor) (bs : CliqueBank) : CliqueProjection :=
  (cliqueShared b bs,(cliquePrivate b bs).length,b.2)

def cliqueProjectedSize (p : CliqueProjection) : Nat := p.1.length+p.2.1

def cliqueClampCount (n lo hi : Nat) : Nat := min hi (max (n/2) lo)

def cliqueProjectedCount (p : CliqueProjection) (a : Nat→Bool) : Nat :=
  let lo := p.1.countP a
  cliqueClampCount (cliqueProjectedSize p) lo (lo+p.2.1)

def cliqueCountDeviation (n i : Nat) : Int := 2*(i:Int)-(n:Int)

def cliqueCountScore (n i : Nat) (w : Int) : Int :=
  w*((cliqueCountDeviation n i)^2-(n:Int))

def cliqueProjectedScore (p : CliqueProjection) (a : Nat→Bool) : Int :=
  cliqueCountScore (cliqueProjectedSize p) (cliqueProjectedCount p a) p.2.2

theorem clique_projected_size (b : CliqueFactor) (bs : CliqueBank) :
    cliqueProjectedSize (cliqueProjectFactor b bs)=b.1.length := by
  have perm : ((cliqueShared b bs)++(cliquePrivate b bs)).Perm b.1 := List.filter_append_perm _ _
  simpa [cliqueProjectedSize,cliqueProjectFactor] using perm.length_eq

theorem clique_clamp_interval {n lo hi : Nat} (ordered : lo≤hi) :
    lo≤cliqueClampCount n lo hi ∧ cliqueClampCount n lo hi≤hi := by
  unfold cliqueClampCount
  exact ⟨le_min ordered (le_max_right ..),min_le_left ..⟩

private theorem int_square_le_of_nonneg_le {a b : Int} (pos : 0≤a) (order : a≤b) :
    a^2≤b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr order) (show 0≤b+a by omega)]

private theorem int_square_le_of_nonpos_ge {a b : Int} (neg : a≤0) (order : b≤a) :
    a^2≤b^2 := by
  have h := int_square_le_of_nonneg_le (a:= -a) (b:= -b) (by omega) (by omega)
  nlinarith

theorem clique_clamp_square_min (n lo hi i : Nat) (lower : lo ≤ i) (upper : i ≤ hi) :
    (cliqueCountDeviation n (cliqueClampCount n lo hi))^2≤(cliqueCountDeviation n i)^2 := by
  by_cases high : n/2<lo
  · have eq : cliqueClampCount n lo hi=lo := by
      simp [cliqueClampCount,max_eq_right (Nat.le_of_lt high),min_eq_right (lower.trans upper)]
    rw [eq]
    apply int_square_le_of_nonneg_le <;> unfold cliqueCountDeviation <;> omega
  · by_cases low : hi<n/2
    · have eq : cliqueClampCount n lo hi=hi := by
        simp [cliqueClampCount,max_eq_left (Nat.le_of_not_gt high),min_eq_left (Nat.le_of_lt low)]
      rw [eq]
      apply int_square_le_of_nonpos_ge <;> unfold cliqueCountDeviation <;> omega
    · have eq : cliqueClampCount n lo hi=n/2 := by
        simp [cliqueClampCount,max_eq_left (Nat.le_of_not_gt high),min_eq_right (Nat.le_of_not_gt low)]
      rw [eq]
      by_cases side : i≤n/2
      · apply int_square_le_of_nonpos_ge <;> unfold cliqueCountDeviation <;> omega
      · have h := int_square_le_of_nonneg_le
          (a:= -(cliqueCountDeviation n (n/2))) (b:=cliqueCountDeviation n i)
          (by unfold cliqueCountDeviation; omega) (by unfold cliqueCountDeviation; omega)
        nlinarith

theorem clique_count_score_read (b : CliqueFactor) (a : Nat→Bool) :
    (cliqueCountScore b.1.length (b.1.countP a) b.2:ℚ)=2*energyCost a (uniform b.1 b.2) := by
  have square := uniform_square a b.1 b.2
  rw [tally_count] at square
  simpa [cliqueCountScore,cliqueCountDeviation,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast]
    using square.symm

theorem clique_private_count_range (b : CliqueFactor) (bs : CliqueBank) (a c : Nat→Bool)
    (agree : ∀ v∈cliqueShared b bs,c v=a v) :
    (cliqueShared b bs).countP a≤b.1.countP c ∧
      b.1.countP c≤(cliqueShared b bs).countP a+(cliquePrivate b bs).length := by
  let shared := cliqueShared b bs
  let hidden := cliquePrivate b bs
  have perm : (shared++hidden).Perm b.1 := List.filter_append_perm _ _
  have cs : shared.countP c=shared.countP a := by
    apply List.countP_congr
    intro v hv
    rw [agree v hv]
  have count : (shared++hidden).countP c=b.1.countP c := by
    simp only [List.countP_eq_length_filter]
    exact (perm.filter c).length_eq
  rw [List.countP_append,cs] at count
  have bound := List.countP_le_length (l:=hidden) (p:=c)
  change shared.countP a ≤ b.1.countP c ∧ b.1.countP c ≤ shared.countP a+hidden.length
  omega

theorem clique_private_project_lower (b : CliqueFactor) (bs : CliqueBank) (a c : Nat→Bool)
    (pos : 0≤b.2) (agree : ∀ v∈cliqueShared b bs,c v=a v) :
    (cliqueProjectedScore (cliqueProjectFactor b bs) a:ℚ)≤2*energyCost c (uniform b.1 b.2) := by
  obtain ⟨low,high⟩ := clique_private_count_range b bs a c agree
  have square := clique_clamp_square_min b.1.length _ _ _ low high
  have le : cliqueCountScore b.1.length
      (cliqueClampCount b.1.length ((cliqueShared b bs).countP a)
        ((cliqueShared b bs).countP a+(cliquePrivate b bs).length)) b.2≤
      cliqueCountScore b.1.length (b.1.countP c) b.2 := by
    unfold cliqueCountScore
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right square _) pos
  rw [← clique_count_score_read]
  unfold cliqueProjectedScore cliqueProjectedCount
  rw [clique_projected_size]
  exact_mod_cast le

theorem clique_private_project_attained (b : CliqueFactor) (bs : CliqueBank) (a : Nat→Bool)
    (nd : b.1.Nodup) :
    ∃ c : Nat→Bool,(∀ v∈cliqueBankNames bs,c v=a v) ∧
      (cliqueProjectedScore (cliqueProjectFactor b bs) a:ℚ)=2*energyCost c (uniform b.1 b.2) := by
  let lo := (cliqueShared b bs).countP a
  let hi := lo+(cliquePrivate b bs).length
  let k := cliqueClampCount b.1.length lo hi
  have ordered : lo≤hi := Nat.le_add_right ..
  obtain ⟨low,high⟩ := clique_clamp_interval (n:=b.1.length) ordered
  obtain ⟨c,agree,count⟩ := clique_private_count_lift b bs a k nd low high
  refine ⟨c,agree,?_⟩
  rw [← clique_count_score_read,count]
  unfold cliqueProjectedScore cliqueProjectedCount
  rw [clique_projected_size]
  rfl

theorem clique_private_project_exact (b : CliqueFactor) (bs : CliqueBank) (a : Nat→Bool) (target : Int)
    (nd : b.1.Nodup) (pos : 0≤b.2) :
    (cliqueProjectedScore (cliqueProjectFactor b bs) a:ℚ)≤2*(target:ℚ) ↔
    ∃ c : Nat→Bool,(∀ v∈cliqueBankNames bs,c v=a v) ∧
      energyCost c (uniform b.1 b.2)≤(target:ℚ) := by
  constructor
  · intro low
    obtain ⟨c,agree,eq⟩ := clique_private_project_attained b bs a nd
    exact ⟨c,agree,by linarith⟩
  · rintro ⟨c,agree,paid⟩
    have low := clique_private_project_lower b bs a c pos
      (fun v hv=>agree v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2))
    linarith

#print axioms clique_clamp_square_min
#print axioms clique_private_count_range
#print axioms clique_private_project_lower
#print axioms clique_private_project_attained
#print axioms clique_private_project_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

