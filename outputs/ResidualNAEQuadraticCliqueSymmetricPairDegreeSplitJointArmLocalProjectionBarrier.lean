import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAnchoredFeedbackRun

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def halfBalanceEnergy (n : Nat) : Energy := (-(n : Int),uniform (List.range (2*n)) 1)

def trueSupport (n : Nat) (a : Nat→Bool) : Finset Nat :=
  (Finset.range (2*n)).filter (fun v=>a v=true)

theorem trueSupport_card (n : Nat) (a : Nat→Bool) :
    (trueSupport n a).card=(List.range (2*n)).countP a := by
  have same : ((List.range (2*n)).filter a).toFinset=trueSupport n a := by
    ext v
    simp [trueSupport]
  rw [← same,List.toFinset_card_of_nodup ((List.nodup_range).filter _),List.countP_eq_length_filter]

theorem half_balance_exact (n : Nat) (a : Nat→Bool) :
    energyCost a (halfBalanceEnergy n).2≤((halfBalanceEnergy n).1:ℚ)↔(trueSupport n a).card=n := by
  have square := uniform_square a (List.range (2*n)) 1
  rw [tally_count,List.length_range,← trueSupport_card] at square
  push_cast at square
  change energyCost a (uniform (List.range (2*n)) 1)≤((- (n : Int)) : ℚ)↔_
  push_cast
  constructor
  · intro paid
    have zero : (2*((trueSupport n a).card:ℚ)-2*(n:ℚ))^2=0 := by
      norm_num at square
      nlinarith [sq_nonneg (2*((trueSupport n a).card:ℚ)-2*(n:ℚ))]
    have eq : 2*((trueSupport n a).card:ℚ)-2*(n:ℚ)=0 := by
      rw [pow_two,mul_eq_zero] at zero
      exact zero.elim id id
    exact_mod_cast (show ((trueSupport n a).card:ℚ)=(n:ℚ) by linarith)
  · intro eq
    rw [eq] at square
    norm_num at square
    linarith

theorem half_balance_extend (n : Nat) (S : Finset Nat) (a : Nat→Bool)
    (inside : S⊆Finset.range (2*n)) (small : S.card≤n) :
    ∃ b : Nat→Bool, (∀ v∈S,b v=a v) ∧ energyCost b (halfBalanceEnergy n).2≤((halfBalanceEnergy n).1:ℚ) := by
  let on := S.filter (fun v=>a v=true)
  have onIn : on⊆S := Finset.filter_subset _ _
  have onSmall : on.card≤n := (Finset.card_le_card onIn).trans small
  have room : n-on.card≤((Finset.range (2*n))\S).card := by
    rw [Finset.card_sdiff_of_subset inside,Finset.card_range]
    omega
  obtain ⟨pad,padIn,padSize⟩ := Finset.exists_subset_card_eq room
  let chosen := on∪pad
  have disjoint : Disjoint on pad := by
    apply Finset.disjoint_left.mpr
    intro v hv hp
    exact (Finset.mem_sdiff.mp (padIn hp)).2 (onIn hv)
  have size : chosen.card=n := by
    rw [Finset.card_union_of_disjoint disjoint,padSize]
    omega
  have chosenIn : chosen⊆Finset.range (2*n) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact inside (onIn h)
    · exact (Finset.mem_sdiff.mp (padIn h)).1
  let b : Nat→Bool := fun v=>decide (v∈chosen)
  have support : trueSupport n b=chosen := by
    ext v
    simp only [trueSupport,Finset.mem_filter,b,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun h=>⟨chosenIn h,h⟩⟩
  refine ⟨b,?_,(half_balance_exact n b).mpr (support.symm ▸ size)⟩
  intro v hv
  have absent : v∉pad := fun hp=>(Finset.mem_sdiff.mp (padIn hp)).2 hv
  cases bit : a v <;> simp [b,chosen,on,hv,absent,bit]

theorem half_balance_overflow (n : Nat) (positive : 0<n) (b : Nat→Bool)
    (all : ∀ v∈Finset.range (n+1),b v=true) :
    ¬(energyCost b (halfBalanceEnergy n).2≤((halfBalanceEnergy n).1:ℚ)) := by
  intro paid
  have size := (half_balance_exact n b).mp paid
  have sub : Finset.range (n+1)⊆trueSupport n b := by
    intro v hv
    have bound := Finset.mem_range.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),all v hv⟩
  have inequality := Finset.card_le_card sub
  rw [Finset.card_range,size] at inequality
  omega

theorem half_balance_all_anchors (n : Nat) (large : 3≤n) (root : Nat) (q : AnchorCase)
    (valid : anchorCaseValid root q) (rIn : root<2*n) (uIn : q.1.1<2*n) (vIn : q.1.2<2*n) :
    Feasible (anchorProjection (halfBalanceEnergy n) root q) := by
  let S : Finset Nat := {root,q.1.1,q.1.2}
  have inside : S⊆Finset.range (2*n) := by
    intro v hv
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact Finset.mem_range.mpr rIn
    · exact Finset.mem_range.mpr uIn
    · exact Finset.mem_range.mpr vIn
  have small : S.card≤n := by
    have eq : S.card=3 := by simp [S,valid.1,valid.2.1,valid.2.2]
    omega
  let a : Nat→Bool := fun v=>if v=q.1.1 then q.2.1 else if v=q.1.2 then q.2.2 else false
  obtain ⟨b,agree,paid⟩ := half_balance_extend n S a inside small
  have base : b root=false := by simpa [a,valid.2.1,valid.2.2] using agree root (by simp [S])
  have first : b q.1.1=q.2.1 := by simpa [a] using agree q.1.1 (by simp [S])
  have second : b q.1.2=q.2.2 := by simpa [a,Ne.symm valid.1] using agree q.1.2 (by simp [S])
  exact (anchor_projection_exact _ _ _ valid).mpr ⟨b,by simp [anchorRelative,base,first],by simp [anchorRelative,base,second],paid⟩

theorem half_balance_no_bounded_denial (n : Nat) (positive : 0<n) :
    (∀ S : Finset Nat, S⊆Finset.range (2*n) → S.card≤n → ∀ a : Nat→Bool,
      ∃ b : Nat→Bool, (∀ v∈S,b v=a v) ∧ energyCost b (halfBalanceEnergy n).2≤((halfBalanceEnergy n).1:ℚ)) ∧
    ¬(energyCost (fun _=>true) (halfBalanceEnergy n).2≤((halfBalanceEnergy n).1:ℚ)) :=
  ⟨fun S inside small a=>half_balance_extend n S a inside small,
   half_balance_overflow n positive _ (fun _ _=>rfl)⟩

def minimalTrueOverflows (n : Nat) : Finset (Finset Nat) :=
  (Finset.range (2*n)).powersetCard (n+1)

theorem half_balance_minimal_true_overflow {n : Nat} {S : Finset Nat}
    (member : S∈minimalTrueOverflows n) :
    (∀ a : Nat→Bool, (∀ v∈S,a v=true) →
      ¬(energyCost a (halfBalanceEnergy n).2≤((halfBalanceEnergy n).1:ℚ))) ∧
    (∀ T : Finset Nat, T⊂S → ∃ a : Nat→Bool, (∀ v∈T,a v=true) ∧
      energyCost a (halfBalanceEnergy n).2≤((halfBalanceEnergy n).1:ℚ)) := by
  obtain ⟨inside,size⟩ := Finset.mem_powersetCard.mp member
  constructor
  · intro a all paid
    have sub : S⊆trueSupport n a := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨inside hv,all _ hv⟩
    have impossible := Finset.card_le_card sub
    rw [size,(half_balance_exact n a).mp paid] at impossible
    omega
  · intro T strict
    have small := Finset.card_lt_card strict
    rw [size] at small
    exact half_balance_extend n T (fun _=>true) (strict.le.trans inside) (by omega)

theorem half_balance_minimal_overflow_count (n : Nat) :
    (minimalTrueOverflows n).card=Nat.choose (2*n) (n+1) := by
  simp [minimalTrueOverflows,Finset.card_powersetCard]

private theorem central_adjacent_exp (k : Nat) :
    2^k≤Nat.choose (2*(k+1)) (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have step : Nat.choose (2*(k+1)+2) (k+3) =
        Nat.choose (2*(k+1)) (k+1)+2*Nat.choose (2*(k+1)) (k+2)+
          Nat.choose (2*(k+1)) (k+3) := by
      rw [Nat.choose_succ_succ (2*(k+1)+1) (k+2),
        Nat.choose_succ_succ (2*(k+1)) (k+1),
        Nat.choose_succ_succ (2*(k+1)) (k+2)]
      simp only [Nat.succ_eq_add_one]
      rw [show k+1+1=k+2 by omega,show k+2+1=k+3 by omega]
      omega
    rw [show 2*(k+1+1)=2*(k+1)+2 by omega,pow_succ,step]
    omega

theorem half_balance_minimal_overflow_exponential (k : Nat) :
    2^k≤(minimalTrueOverflows (k+1)).card := by
  rw [half_balance_minimal_overflow_count]
  exact central_adjacent_exp k

#print axioms half_balance_exact
#print axioms half_balance_extend
#print axioms half_balance_overflow
#print axioms half_balance_all_anchors
#print axioms half_balance_no_bounded_denial
#print axioms half_balance_minimal_true_overflow
#print axioms half_balance_minimal_overflow_count
#print axioms half_balance_minimal_overflow_exponential

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

