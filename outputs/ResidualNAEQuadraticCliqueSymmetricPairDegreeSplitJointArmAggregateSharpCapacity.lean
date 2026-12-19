import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregatePrivatePeelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000

theorem clique_private_count_lift (b : CliqueFactor) (bs : CliqueBank) (a : Nat→Bool) (i : Nat)
    (nd : b.1.Nodup) (low : (cliqueShared b bs).countP a ≤ i)
    (high : i ≤ (cliqueShared b bs).countP a+(cliquePrivate b bs).length) :
    ∃ c : Nat→Bool,(∀ v∈cliqueBankNames bs,c v=a v) ∧ b.1.countP c=i := by
  let shared := cliqueShared b bs
  let hidden := cliquePrivate b bs
  change shared.countP a ≤ i at low
  change i ≤ shared.countP a+hidden.length at high
  have perm : (shared++hidden).Perm b.1 := List.filter_append_perm _ _
  let need := i-shared.countP a
  have room : need ≤ hidden.length := by dsimp [need]; omega
  let chosen := hidden.take need
  let c : Nat→Bool := fun v=>if (cliqueBankNames bs).contains v then a v else chosen.contains v
  have agree : ∀ v∈cliqueBankNames bs,c v=a v := by
    intro v hv
    simp [c,hv]
  have cs : shared.countP c=shared.countP a := by
    apply List.countP_congr
    intro v hv
    rw [agree v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)]
  have cp : hidden.countP c=hidden.countP chosen.contains := by
    apply List.countP_congr
    intro v hv
    have no := (List.mem_filter.mp hv).2
    have off : (cliqueBankNames bs).contains v=false := by simpa using no
    unfold c
    rw [off]
    simp
  have hiddenCount : hidden.countP chosen.contains=need := by
    rw [List.countP_eq_length_filter]
    exact TwoClasses.take_count hidden (nd.filter _) room
  have same : (shared++hidden).countP c=b.1.countP c := by
    simp only [List.countP_eq_length_filter]
    exact (perm.filter c).length_eq
  rw [List.countP_append,cs,cp,hiddenCount] at same
  dsimp [need] at same
  exact ⟨c,agree,by omega⟩

theorem clique_factor_floor_tally_iff (b : CliqueFactor) (a : Nat→Bool) (positive : 0<b.2) :
    energyCost a (uniform b.1 b.2)=(cliqueFactorFloor b:ℚ) ↔
      (tally a b.1)^2=((b.1.length%2:Nat):ℚ) := by
  have square := uniform_square a b.1 b.2
  have count : (2:ℚ)*(b.1.length/2:Nat)=(b.1.length:ℚ)-(b.1.length%2:Nat) := by
    have intEq : (2:Int)*((b.1.length/2:Nat):Int)=(b.1.length:Int)-((b.1.length%2:Nat):Int) := by omega
    have cast := congrArg (fun z : Int=>(z:ℚ)) intEq
    push_cast at cast
    exact cast
  have wpos : (0:ℚ)<b.2 := by exact_mod_cast positive
  simp only [cliqueFactorFloor,minimum,Int.cast_neg,Int.cast_mul,Int.cast_natCast]
  constructor
  · intro paid
    rw [paid] at square
    have zero : (b.2:ℚ)*((tally a b.1)^2-((b.1.length%2:Nat):ℚ))=0 := by
      linear_combination -square - (b.2:ℚ)*count
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (ne_of_gt wpos))
  · intro balanced
    rw [balanced] at square
    linear_combination square/2 + (b.2:ℚ)*count/2

theorem clique_private_sharp_capacity (b : CliqueFactor) (bs : CliqueBank)
    (nd : b.1.Nodup) (positive : 0<b.2) :
    ((cliqueShared b bs).length≤(cliquePrivate b bs).length+1) ↔
    (∀ a : Nat→Bool,∃ c : Nat→Bool,(∀ v∈cliqueBankNames bs,c v=a v) ∧
      energyCost c (uniform b.1 b.2)=(cliqueFactorFloor b:ℚ)) := by
  let shared := cliqueShared b bs
  let hidden := cliquePrivate b bs
  let n := b.1.length
  have perm : (shared++hidden).Perm b.1 := List.filter_append_perm _ _
  have len : shared.length+hidden.length=n := by simpa using perm.length_eq
  constructor
  · intro enough a
    change shared.length ≤ hidden.length+1 at enough
    let s := shared.countP a
    let i := max (n/2) s
    have small : s ≤ shared.length := List.countP_le_length ..
    have half : n/2 ≤ hidden.length := by omega
    have lo : s ≤ i := Nat.le_max_right ..
    have hi : i ≤ s+hidden.length := max_le (by omega) (by omega)
    obtain ⟨c,agree,chosen⟩ := clique_private_count_lift b bs a i nd lo hi
    have floorLe : n/2 ≤ i := Nat.le_max_left ..
    have ceilGe : i ≤ (n+1)/2 := max_le (by omega) (by omega)
    have sq : (tally c b.1)^2=((n%2:Nat):ℚ) := by
      rw [tally_count,chosen]
      change ((2*(i:Int)-(n:Int):Int):ℚ)^2=((n%2:Nat):ℚ)
      have types : n%2=0∨n%2=1 := by omega
      rcases types with even|odd
      · have z : 2*(i:Int)-(n:Int)=0 := by omega
        norm_num [z,even]
      · have z : 2*(i:Int)-(n:Int)=1∨2*(i:Int)-(n:Int)= -1 := by omega
        rcases z with z|z <;> norm_num [z,odd]
    exact ⟨c,agree,(clique_factor_floor_tally_iff b c positive).mpr sq⟩
  · intro every
    by_contra! deficit
    change hidden.length+1 < shared.length at deficit
    obtain ⟨c,agree,paid⟩ := every (fun _=>true)
    have all : ∀ v∈shared,c v=true := fun v hv=>agree v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)
    have filled : shared.countP c=shared.length := by
      rw [List.countP_eq_length_filter,List.filter_eq_self.mpr all]
    have countEq : (shared++hidden).countP c=b.1.countP c := by
      simp only [List.countP_eq_length_filter]
      exact (perm.filter c).length_eq
    rw [List.countP_append,filled] at countEq
    have big : (2:Int)*(b.1.countP c:Int)-(n:Int)≥2 := by omega
    have lower : (2:ℚ)≤tally c b.1 := by
      rw [tally_count]
      exact_mod_cast big
    have square := (clique_factor_floor_tally_iff b c positive).mp paid
    have parity : ((n%2:Nat):ℚ)≤1 := by exact_mod_cast (show n%2≤1 by omega)
    change (tally c b.1)^2=((n%2:Nat):ℚ) at square
    nlinarith [sq_nonneg (tally c b.1-2)]

def cliqueSharpCanPeel (b : CliqueFactor) (bs : CliqueBank) : Bool :=
  decide ((cliqueShared b bs).length≤(cliquePrivate b bs).length+1)

theorem clique_sharp_can_peel_poly :
    ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>cliqueSharpCanPeel p.1 p.2)
      (encPair (encPair (encList encNat) encIntBin) (encList (encPair (encList encNat) encIntBin))) encBool :=
  unary_le' ((length_list encNat).comp clique_shared_poly)
    (unary_add' ((length_list encNat).comp clique_private_poly) (const 1))

theorem clique_sharp_capacity_strict_control :
    cliqueCanPeel ([0,1,2],2) [([0,1],1)]=false ∧
    cliqueSharpCanPeel ([0,1,2],2) [([0,1],1)]=true := by decide +kernel

theorem clique_sharp_capacity_next_gap :
    cliqueSharpCanPeel ([0,1,2,3],2) [([0,1,2],1)]=false := by decide +kernel

#print axioms clique_private_count_lift
#print axioms clique_factor_floor_tally_iff
#print axioms clique_private_sharp_capacity
#print axioms clique_sharp_can_peel_poly
#print axioms clique_sharp_capacity_strict_control
#print axioms clique_sharp_capacity_next_gap

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

