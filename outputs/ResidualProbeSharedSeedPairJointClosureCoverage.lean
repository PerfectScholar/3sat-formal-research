import ResidualProbeSharedSeedPairJointClosureNative
import ResidualProbeSharedSeedPairDegreeTwoCoverage

/-! Reopening reduction phases matters, and a folded loop can force a dense vertex. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups)
open Edge.Coverage (full5)
open Star.Coverage (clique_minimum)

def square : Edges := [(0,2),(0,3),(1,2),(1,3)]
def diamond : Edges := (0,1) :: square

theorem one_edge_comparison :
    simplify square = some ([(1,0),(1,0)],1) ∧
    loopPins [(1,0),(1,0)] = [] ∧ hubs [(1,0),(1,0)] = [0] ∧
    simplify diamond = some ([(2,2),(2,3),(2,3)],1) ∧
    loopPins [(2,2),(2,3),(2,3)] = [2] ∧
    close square = ([],2) ∧ close diamond = ([],2) := by decide +kernel

def reopening : Groups :=
  [[0,3],[0,6],[1,3],[1,6],[2,3],[2,4],[2,5],[3,4],[3,5],[4,5],[5,6]]

def afterFirstFold : Edges :=
  [(1,0),(1,0),(2,0),(2,4),(2,5),(0,4),(0,5),(4,5),(5,0)]

def afterLeaf : Edges := [(2,4),(2,5),(4,5)]

set_option maxHeartbeats 1800000 in
theorem phased_gap :
    Folding.prepared (edges reopening) = (afterFirstFold,1) ∧
    Closure.close afterFirstFold = (afterLeaf,1) ∧
    Folding.choose afterLeaf = some (2,4,5) := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem reopened_trace :
    simplify (edges reopening) = some (afterFirstFold,1) ∧
    simplify afterFirstFold = some (afterLeaf,1) ∧
    simplify afterLeaf = some ([(2,2)],1) ∧
    simplify [(2,2)] = some ([],1) ∧ close (edges reopening) = ([],4) := by
  decide +kernel

theorem reopened_minimum : minimum (edges reopening) = some 4 := by
  have final : close (edges reopening) = ([],4) := reopened_trace.2.2.2.2
  have zero : Star.minimum [] = some 0 := by decide
  simp [minimum,final,zero]

def denseTriangle : Groups :=
  full5 ++ [[0,5],[1,5],[2,5],[3,5],[4,5]] ++ [[5,6],[6,7],[7,5]]

set_option maxHeartbeats 1800000 in
theorem dense_loop_consumed : close (edges denseTriangle) = (edges full5,2) := by
  decide +kernel

theorem dense_minimum : minimum (edges denseTriangle) = some 6 := by
  simp [minimum,dense_loop_consumed,clique_minimum]

def allowed : List Nat := List.range 7

theorem guarded_reopening :
    attempt (grouped reopening allowed 3,(reopening,allowed)) = some false ∧
    attempt (grouped reopening allowed 4,(reopening,allowed)) = some true := by
  have normal : normalized (reopening,allowed) = reopening := by decide
  have units : singles reopening = [] := by decide
  have rest : residual reopening [] = reopening := by decide
  have pairs : pairOnly reopening = true := by decide
  have filled : reopening.any List.isEmpty = false := by decide
  have lower : (grouped reopening allowed 3).2.2 = 3 := rfl
  have upper : (grouped reopening allowed 4).2.2 = 4 := rfl
  constructor <;> simp [attempt,within,lower,upper,normal,units,rest,pairs,filled,reopened_minimum]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Coverage
