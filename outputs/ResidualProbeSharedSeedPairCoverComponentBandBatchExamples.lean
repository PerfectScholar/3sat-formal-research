import ResidualProbeSharedSeedPairCoverComponentBandBatchNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands

open TwinQuotient (WeightedQuery)
open ComplementJoin (totalCost)
open Function

set_option maxHeartbeats 1800000

private def loopedPath : Edges := [(0,0),(0,1),(1,2),(2,2),(2,3)]
private def copy : Edges := loopedPath.map fun e => (e.1+4,e.2+4)
private def high : Nat := 2^20
private def bothWeights : Edges := [(0,1),(1,1),(2,1),(3,1),(4,high),(5,high),(6,high),(7,high)]
private def twoPaths (b : Nat) : WeightedQuery := ((loopedPath++copy,bothWeights),b)
private def threshold : Nat := 2+2*high

private theorem leftPrice :
    RookComponentPrice.localMinimum (loopedPath,bothWeights) = none ∧
      estimate 1 (loopedPath,bothWeights) = (2,2) := by
  decide +kernel

private theorem rightPrice :
    RookComponentPrice.localMinimum (copy,bothWeights) = none ∧
      estimate 1 (copy,bothWeights) = (2*high,2*high) := by
  decide +kernel

private theorem path_components : Components.split (loopedPath ++ copy) = [loopedPath,copy] := by
  decide +kernel

private theorem path_catalog (b : Nat) :
    catalog 1 (twoPaths b).1 = [(loopedPath,(2,2)),(copy,(2*high,2*high))] := by
  unfold catalog
  change (Components.split (loopedPath++copy)).map _ = _
  rw [path_components]
  simp [twoPaths,leftPrice.2,rightPrice.2]

private theorem accept_terminal : Closure.finish IndependentJoin.accepted = some true := by decide +kernel
private theorem reject_terminal : Closure.finish WeightedTwins.rejected = some false := by decide +kernel

theorem sums_two_previously_unpriced_components :
    RookComponentPrice.minimum (twoPaths threshold).1 = none ∧
    portfolio 1 0 (twoPaths threshold) = some true ∧
    portfolio 1 0 (twoPaths (threshold-1)) = some false := by
  have old : RookComponentPrice.minimum (twoPaths threshold).1 = none := by
    unfold RookComponentPrice.minimum
    change Components.sumCosts ((Components.split (loopedPath ++ copy)).map _) = none
    rw [path_components]
    simp [twoPaths,Components.sumCosts,leftPrice.1]
  have yes : plan 1 (twoPaths threshold) = some IndependentJoin.accepted := by
    unfold plan
    rw [path_catalog]
    decide +kernel
  have no : plan 1 (twoPaths (threshold-1)) = some WeightedTwins.rejected := by
    unfold plan
    rw [path_catalog]
    decide +kernel
  exact ⟨old,by simp [portfolio,solve,yes,continueWith,accept_terminal],
    by simp [portfolio,solve,no,continueWith,reject_terminal]⟩

private def loopedCycle : Edges := [(0,0),(2,2),(0,1),(1,2),(2,3),(3,4),(4,0)]
private def edge : Edges := [(10,11)]
private def mixWeights : Edges := [(0,1),(1,1),(2,1),(3,1),(4,1),(10,2),(11,4)]
private def mixed (b : Nat) : WeightedQuery := ((loopedCycle++edge,mixWeights),b)
private def residual : WeightedQuery := ((loopedCycle,mixWeights),3)

private theorem cycleBand : estimate 1 (loopedCycle,mixWeights) = (0,5) := by decide +kernel
private theorem edgeBand : estimate 1 (edge,mixWeights) = (2,2) := by decide +kernel

private theorem mixed_catalog (b : Nat) :
    catalog 1 (mixed b).1 = [(loopedCycle,(0,5)),(edge,(2,2))] := by
  have parts : Components.split (loopedCycle++edge) = [loopedCycle,edge] := by decide +kernel
  unfold catalog
  change (Components.split (loopedCycle++edge)).map _ = _
  rw [parts]
  simp [mixed,cycleBand,edgeBand]

theorem settles_only_the_priced_component :
    plan 1 (mixed 5) = some residual ∧
    plan 1 (mixed 1) = some WeightedTwins.rejected ∧
    plan 1 (mixed 7) = some IndependentJoin.accepted := by
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold plan
    rw [mixed_catalog]
    decide +kernel

private def heavyJoin : Input :=
  (loopedCycle++[(0,10),(1,10),(2,10),(3,10),(4,10)],
    [(0,1),(1,1),(2,1),(3,1),(4,1),(10,10)])

theorem cheaper_branch_dominates_unpriced_one :
    RookComponentPrice.localMinimum heavyJoin = none ∧
    (ComplementSeparator.Repeated.run 1 (ComplementSeparator.input heavyJoin.1)).2 =
      [[0,10],[0,3,1,4,2]] ∧
    partBand heavyJoin (totalCost (heavyJoin,0)) [0,3,1,4,2] = (10,15) ∧
    estimate 1 heavyJoin = (5,5) := by
  have raw : RookComponentPrice.localMinimum heavyJoin = none := by decide +kernel
  have leaves : (ComplementSeparator.Repeated.run 1 (ComplementSeparator.input heavyJoin.1)).2 =
      [[0,10],[0,3,1,4,2]] := by decide +kernel
  have unknown : partBand heavyJoin (totalCost (heavyJoin,0)) [0,3,1,4,2] = (10,15) := by decide +kernel
  refine ⟨raw,leaves,unknown,?_⟩
  rw [estimate,raw]
  unfold separatorBands
  dsimp only
  rw [leaves]
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands
