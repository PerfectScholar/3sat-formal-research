import ResidualProbeSharedSeedPairCoverThresholdClosureNative
import ResidualProbeSharedSeedPairCoverFactoredClosureExamples

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.Threshold.Examples

open Function
open TwinQuotient (WeightedQuery weightedWithin)
open FixedPadding (forcedVertices peel pad)

private def prices : Edges := [(0,6),(1,11),(2,4),(3,5)]
private def ladder (budget : Nat) : WeightedQuery := (([(0,1),(2,3)],prices),budget)
private def residual (budget : Nat) : WeightedQuery := (([(2,3)],prices),budget)
private def settled : WeightedQuery := (([],prices),0)

set_option maxRecDepth 10000
set_option maxHeartbeats 650000

theorem second_threshold_appears :
    forcedVertices (ladder 10) = [0] ∧ step 0 (ladder 10) = some (residual 4) ∧
    forcedVertices (residual 4) = [2] ∧ step 0 (residual 4) = some settled ∧
    step 0 settled = none := by decide +kernel

private theorem closes_in_two {width : Nat} {q mid out : WeightedQuery}
    (one : step width q = some mid) (two : step width mid = some out)
    (stopped : step width out = none) (enough : 2 ≤ fuel q) : close width q = out := by
  have first : tick width q = mid := by simp [tick,Schedule.tick,one]
  have second : tick width mid = out := by simp [tick,Schedule.tick,two]
  have hit : (tick width)^[2] q = out := by
    change tick width (tick width q) = out
    rw [first,second]
  have noMove : step width ((tick width)^[2] q) = none := by rw [hit,stopped]
  exact (close_eq_at_stop enough noMove).trans hit

theorem ladder_answers : solve 0 (ladder 10) = some true ∧ solve 0 (ladder 9) = some false := by
  have yes := closes_in_two second_threshold_appears.2.1 second_threshold_appears.2.2.2.1
    second_threshold_appears.2.2.2.2 (by decide)
  have first : step 0 (ladder 9) = some (residual 3) := by decide +kernel
  have second : step 0 (residual 3) = some WeightedTwins.rejected := by decide +kernel
  have done : step 0 WeightedTwins.rejected = none := by simp [step]
  have no := closes_in_two first second done (by decide)
  constructor
  · simpa only [solve,yes] using (show finish settled = some true by decide +kernel)
  · simpa only [solve,no] using (show finish WeightedTwins.rejected = some false by decide +kernel)

theorem boundary_can_create_a_threshold_move :
    let q := Closure.Examples.query 6
    let after := Closure.Examples.reduced 0
    forcedVertices q = [] ∧ step 1 q = some after ∧
      forcedVertices after ≠ [] ∧ step 1 after = some WeightedTwins.rejected := by
  have absent : forcedVertices (Closure.Examples.query 6) = [] := by decide +kernel
  refine ⟨absent,(step_boundary absent).trans Closure.Examples.first_false_step,?_,?_⟩
  · decide +kernel
  · decide +kernel

private def source (b : Nat) : FixedPadding.Query := ([(10,11)],b)
private def recovered (b : Nat) : WeightedQuery := (([(38,39)],(pad 1 (source b)).1.2),b)

private theorem padding_paid (b : Nat) : step 1 (pad 1 (source b)) = some (recovered b) := by
  have needed : forcedVertices (pad 1 (source b)) ≠ [] := by
    have h : 0 ∈ forcedVertices (pad 1 (source b)) :=
      (FixedPadding.forced_members 1 (source b) 0).mpr (by decide)
    exact fun empty => List.not_mem_nil (empty ▸ h)
  have marker : (0,FixedPadding.size 1) ∈ (pad 1 (source b)).1.1 :=
    FixedPadding.guard_edge (FixedPadding.size_pos 1)
  have regular : pad 1 (source b) ≠ WeightedTwins.rejected := by
    intro same
    have edge : (0,FixedPadding.size 1) ∈ WeightedTwins.rejected.1.1 := same ▸ marker
    have eq := congrArg Prod.snd (List.mem_singleton.mp edge)
    exact (by decide : FixedPadding.size 1 ≠ 0) eq
  exact (step_forced regular needed).trans (congrArg some (FixedPadding.peel_recovers 1 (source b)))

private def afterYes : WeightedQuery := (([],(pad 1 (source 1)).1.2),0)

theorem padded_pair_decided :
    Closure.solve 1 (pad 1 (source 1)) = none ∧ Closure.solve 1 (pad 1 (source 0)) = none ∧
      solve 1 (pad 1 (source 1)) = some true ∧ solve 1 (pad 1 (source 0)) = some false := by
  have yesLast : step 1 (recovered 1) = some afterYes := by decide +kernel
  have noLast : step 1 (recovered 0) = some WeightedTwins.rejected := by decide +kernel
  have yesDone : step 1 afterYes = none := by decide +kernel
  have noDone : step 1 WeightedTwins.rejected = none := by simp [step]
  have yes := closes_in_two (padding_paid 1) yesLast yesDone (by decide +kernel)
  have no := closes_in_two (padding_paid 0) noLast noDone (by decide +kernel)
  refine ⟨FixedPadding.solve_declines _ _,FixedPadding.solve_declines _ _,?_,?_⟩
  · simpa only [solve,yes] using (show finish afterYes = some true by decide +kernel)
  · simpa only [solve,no] using (show finish WeightedTwins.rejected = some false by decide +kernel)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.Threshold.Examples
