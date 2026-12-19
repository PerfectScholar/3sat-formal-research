import ResidualProbeSharedSeedPairDegreeTwoNative
import ResidualProbeSharedSeedPairLeafClosureCoverage

/-! Compare adjacent and separated neighbors, repeated folding, and a guarded dense residual. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Folding.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups)
open Edge.Coverage (full4 full5)
open Star.Coverage (clique_minimum)

def triangle : Edges := [(0,1),(1,2),(2,0)]
def fourCycle : Edges := [(0,1),(1,2),(2,3),(3,0)]
def sevenCycle : Edges := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)]

set_option maxHeartbeats 1800000 in
theorem adjacent_and_separated :
    foldGraph triangle (0,1,2) = [(0,0)] ∧
    foldGraph fourCycle (0,1,3) = [(0,2),(2,0)] ∧
    saturate triangle = ([(1,1)],1) ∧ saturate fourCycle = ([(1,3),(3,1)],1) := by
  decide +kernel

theorem loop_cost :
    Closure.minimum [(1,1)] = some 1 ∧ Closure.minimum [(5,5)] = some 1 ∧ Closure.minimum [] = some 0 := by
  decide +kernel

theorem triangle_loop_required :
    minimum triangle = some 2 ∧ (Closure.minimum []).map (1+·) = some 1 := by
  have packet : prepared triangle = ([(1,1)],1) := by decide +kernel
  simp [minimum,packet,loop_cost.1,loop_cost.2.2]

theorem repeated_fold : saturate sevenCycle = ([(5,5)],3) := by decide +kernel

theorem seven_minimum : minimum sevenCycle = some 4 := by
  have packet : prepared sevenCycle = ([(5,5)],3) := by decide +kernel
  simp [minimum,packet,loop_cost.2.1]

def splitClique : Groups := full4 ++ [[0,5],[1,5],[2,6],[3,6],[4,5],[4,6]]

theorem split_clique_quotient : prepared (edges splitClique) = (edges full5,1) := by decide +kernel

theorem split_clique_minimum : minimum (edges splitClique) = some 5 := by
  have old : Closure.minimum (edges full5) = some 4 :=
    Closure.minimum_preserves (Leaves.minimum_preserves clique_minimum)
  simp [minimum,split_clique_quotient,old]

def allowed : List Nat := List.range 7

theorem guarded_clique :
    attempt (grouped splitClique allowed 4,(splitClique,allowed)) = some false ∧
    attempt (grouped splitClique allowed 5,(splitClique,allowed)) = some true := by
  have normalize : normalized (splitClique,allowed) = splitClique := by decide
  have noForce : singles splitClique = [] := by decide
  have unchanged : residual splitClique [] = splitClique := by decide
  have pair : pairOnly splitClique = true := by decide
  have filled : splitClique.any List.isEmpty = false := by decide
  have four : (grouped splitClique allowed 4).2.2 = 4 := rfl
  have five : (grouped splitClique allowed 5).2.2 = 5 := rfl
  constructor <;>
    simp [attempt,within,four,five,normalize,noForce,unchanged,pair,filled,split_clique_minimum]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Folding.Coverage
