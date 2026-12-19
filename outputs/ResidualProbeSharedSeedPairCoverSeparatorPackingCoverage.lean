import ResidualProbeSharedSeedPairCoverSeparatorPackingNative

/-! Compare strict coverage with a connected input that still exhausts the packet budget. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Packing.Examples

open TwinQuotient (WeightedQuery)
open CoverSeparator (screen)

private def unitQuery (g : Edges) (limit : Nat) : WeightedQuery :=
  ((g,(vertices g).map fun x => (x,1)),limit)

def pentagon : Edges := [(0,1),(1,2),(2,3),(3,4),(4,0)]

def pathEight : Edges := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7)]

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem pentagon_strict :
    (Components.split pentagon).length = 1 ∧
    rounds (unitQuery pentagon 3) = 2 ∧
    SeparatorWitness.run 1 (unitQuery pentagon 3) = none ∧
    (greedyCut 2 1 pentagon (vertices pentagon)).map List.length = some 4 ∧
    run 1 (unitQuery pentagon 3) = some true ∧
    run 1 (unitQuery pentagon 2) = some false := by decide

theorem path_cutoff :
    (Components.split pathEight).length = 1 ∧
    rounds (unitQuery pathEight 4) = 3 ∧
    run 1 (unitQuery pathEight 4) = none ∧
    screen 1 pathEight (vertices pathEight) [0,2,4,6] = true := by decide

theorem path_min_cut {cut : List Nat} (valid : screen 1 pathEight (vertices pathEight) cut = true) :
    4 ≤ cut.toFinset.card := by
  exact (show rounds (unitQuery pathEight 4)+1 = 4 by decide) ▸
    run_lower path_cutoff.2.2.1 valid

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Packing.Examples
