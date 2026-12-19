import ResidualProbeSharedSeedPairEdgeNative
import ResidualProbeSharedSeedPairComponentsCoverage

/-! Bridge controls separate a zero penalty from a necessary extra seed. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Edge.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups)
open PairCover.Coverage (six triangles)
open _root_.CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components.Coverage (joined)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 15000 in
theorem joined_control :
    Components.minimum (edges joined) = none ∧
    check (erasePair (edges joined) (2,3)) = true ∧
    Components.minimum (erasePair (edges joined) (2,3)) = some 4 ∧
    atEdge (edges joined) (2,3) = some 4 ∧
    minimum (edges joined) = some 4 := by
  decide +kernel

theorem nonbridge_control :
    choice (edges joined) = some (0,1) ∧
    (Components.split (erasePair (edges joined) (0,1))).length = 1 := by
  decide +kernel

def avoidLeft : Groups := [[0,1],[1,2],[2,0],[1,3],[2,4]]
def avoidRight : Groups := avoidLeft.map (List.map (· + 5))
def costlyBridge : Groups := avoidLeft ++ avoidRight ++ [[0,5]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
theorem bridge_penalty :
    Components.minimum (erasePair (edges costlyBridge) (0,5)) = some 4 ∧
    atEdge (edges costlyBridge) (0,5) = some 5 := by
  decide +kernel

theorem bridge_penalty_exact :
    Pivot.Exact (edges costlyBridge) 5 ∧
      ¬ ∃ s : Finset Nat,edgeCover (erasePair (edges costlyBridge) (0,5)) s ∧ s.card = 4 ∧
        (0 ∈ s ∨ 5 ∈ s) := by
  have present : (0,5) ∈ edges costlyBridge := by decide
  have best := at_edge_exact present bridge_penalty.2
  exact ⟨best,fun candidate =>
    (by decide : 5 ≠ 4) ((relaxation_gap present (Components.minimum_exact bridge_penalty.1) best).2.2.mpr candidate)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 15000 in
theorem grouped_control :
    cost (joined,six) = some (some 4) ∧
    attempt (grouped joined six 3,(joined,six)) = some false ∧
    attempt (grouped joined six 4,(joined,six)) = some true := by
  decide +kernel

def full4 : Groups := [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
def full5 : Groups := full4 ++ [[0,4],[1,4],[2,4],[3,4]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 15000 in
theorem clique_boundary :
    minimum (edges full4) = some 3 ∧ minimum (edges full5) = none ∧
    Search.Coverage.fixtureCheck full5 3 = false ∧ Search.Coverage.fixtureCheck full5 4 = true := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Edge.Coverage
