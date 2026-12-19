import ResidualProbeSharedSeedPairComponentsNative
import ResidualProbeSharedSeedPairBipartiteCoverage

/-! Compare connected and disconnected odd-cycle obstructions and both pivot branches. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components.Coverage

open PairCover.Coverage (six triangles triangleWithLeaf)
open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups)

def joined : Groups := triangles ++ [[2,3]]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
theorem component_control :
    Pivot.localMinimum (edges triangles) = none ∧
    (split (edges triangles)).length = 2 ∧
    minimum (edges triangles) = some 4 ∧
    (split (edges joined)).length = 1 ∧
    minimum (edges joined) = none := by
  decide +kernel

def favorTake : Edges := [(0,1),(1,2),(2,0),(0,3),(0,4),(0,5)]
def favorOmit : Edges := [(0,1),(1,2),(2,0),(1,3),(1,4),(2,5),(2,6)]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
theorem pivot_branch_control :
    pairMinimum (Pivot.drop favorTake [0]) = some 1 ∧
    Pivot.omission favorTake 0 = some 5 ∧ Pivot.atPivot favorTake 0 = some 2 ∧
    pairMinimum (Pivot.drop favorOmit [0]) = some 2 ∧
    Pivot.omission favorOmit 0 = some 2 ∧ Pivot.atPivot favorOmit 0 = some 2 := by
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
theorem entry_control :
    cost (triangles,six) = some (some 4) ∧
    cost (joined,six) = none ∧
    cost (triangleWithLeaf,[0,1,2]) = some (some 2) ∧
    cost ([[7,8]],six) = some none ∧
    attempt (grouped triangles six 4,(triangles,six)) = some true ∧
    attempt (grouped triangles six 3,(triangles,six)) = some false ∧
    attempt (grouped joined six 4,(triangles,six)) = none := by
  decide +kernel

theorem triangles_optimum : optimum (triangles,six) 4 :=
  cost_optimum entry_control.1

def joinedWitness : List Nat := [1,2,3,4]

theorem joined_budget_four : checkWitness (grouped joined six 4,joinedWitness.map name) = true := by
  decide +kernel

theorem joined_optimum : optimum (joined,six) 4 := by
  have lower (s : Finset Nat) (allowed : s ⊆ six.toFinset) (hit : hits joined s) : 4 ≤ s.card :=
    triangles_optimum.2 s allowed (fun g hg => hit g (List.mem_append_left _ hg))
  have unique : (joinedWitness.map name).Nodup := by decide
  have feasible : grouped joined six 4 ∈ SmallRefutation := by
    refine ⟨(joinedWitness.map name).toFinset,?_,(check_witness_exact _ unique).mp joined_budget_four⟩
    intro v seen
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp seen)
    have all : joinedWitness.all six.contains = true := by decide
    exact List.mem_map_of_mem (List.contains_iff_mem.mp (List.all_eq_true.mp all u hu))
  obtain ⟨s,allowed,count,hit⟩ := (grouped_iff ..).mp feasible
  have legal : s ⊆ six.toFinset := fun _ used => List.mem_toFinset.mpr (allowed _ used)
  exact ⟨⟨s,legal,hit,Nat.le_antisymm count (lower s legal hit)⟩,lower⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components.Coverage
