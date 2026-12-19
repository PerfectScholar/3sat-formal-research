import ResidualProbeSharedSeedPairBipartiteNative

/-! Compare equal-degree overlaps and an odd cycle removed by a forced seed. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups)

def six : List Nat := [0,1,2,3,4,5]
def hexagon : Groups := [[0,1],[1,2],[2,3],[3,4],[4,5],[5,0]]
def triangles : Groups := [[0,1],[1,2],[2,0],[3,4],[4,5],[5,3]]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
theorem same_degree_outcomes : solve (hexagon,six) = some (some 3) ∧ solve (triangles,six) = none := by
  decide +kernel

theorem same_degree_exact_budget :
    grouped hexagon six 2 ∉ SmallRefutation ∧ grouped hexagon six 3 ∈ SmallRefutation ∧
      grouped triangles six 3 ∉ SmallRefutation ∧ grouped triangles six 4 ∈ SmallRefutation := by
  obtain ⟨hex,tri⟩ := same_degree_outcomes
  have two : ¬ (3 ≤ (2 : Nat)) := by decide
  have best := solve_optimum hex
  have triLo : Search.Coverage.fixtureCheck triangles 3 = false := by decide +kernel
  have triHi : Search.Coverage.fixtureCheck triangles 4 = true := by decide +kernel
  refine ⟨fun h => two ((optimum_grouped best).mp h),(optimum_grouped best).mpr (by decide),?_,?_⟩
  · intro h
    have h' : grouped triangles Search.Coverage.allowed 3 ∈ SmallRefutation := h
    exact Bool.false_ne_true (triLo.symm.trans ((Search.Coverage.fixture_correct ..).mpr h'))
  · exact (Search.Coverage.fixture_correct triangles 4).mp triHi

def triangleWithLeaf : Groups := [[0,1],[1,2],[2,0],[0,3]]

set_option maxHeartbeats 2400000 in
theorem whitelist_exposes_bipartite :
    solve (triangleWithLeaf,[0,1,2,3]) = none ∧
    singles (normalized (triangleWithLeaf,[0,1,2])) = [0] ∧
    residual (normalized (triangleWithLeaf,[0,1,2])) [0] = [[1,2]] ∧
    solve (triangleWithLeaf,[0,1,2]) = some (some 2) := by
  decide +kernel

def squareWithThird : Groups := [[0,1,7],[1,2],[2,3],[3,0]]

set_option maxHeartbeats 2400000 in
theorem normalize_before_pair_check :
    pairOnly squareWithThird = false ∧ pairOnly (normalized (squareWithThird,[0,1,2,3])) = true ∧
    solve (squareWithThird,[0,1,2,3]) = some (some 2) ∧
    solve ([[7,8]],[0,1,2,3]) = some none := by
  decide +kernel

theorem guarded_budget_replay :
    attempt (grouped triangleWithLeaf [0,1,2] 2,(triangleWithLeaf,[0,1,2])) = some true ∧
    attempt (grouped triangleWithLeaf [0,1,2] 1,(triangleWithLeaf,[0,1,2])) = some false ∧
    attempt (grouped [[1,2]] [0,1,2] 2,(triangleWithLeaf,[0,1,2])) = none := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Coverage
