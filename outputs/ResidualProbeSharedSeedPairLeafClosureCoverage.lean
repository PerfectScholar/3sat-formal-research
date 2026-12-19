import ResidualProbeSharedSeedPairLeafClosureNative
import ResidualProbeSharedSeedPairLeavesCoverage

/-! Test newly exposed leaves and compare two closely related attachments. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Edge.Coverage (full4 full5 clique_boundary)
open Star.Coverage (clique_minimum)
open Grouped (Groups)
open Function

def evenHandle : Groups := full5 ++ [[4,5],[5,6],[6,7],[7,8]]
def extendedClique : Groups := full5 ++ [[0,5],[1,5],[2,5],[3,5],[4,5]]
def oddHandle : Groups := extendedClique ++ [[5,6],[6,7],[7,8]]

set_option maxHeartbeats 1300000 in
theorem delayed_exposure :
    reduced (edges evenHandle) = (edges full5 ++ [(4,5),(5,6)],1) ∧
    reduced (edges oddHandle) = (Leaves.Coverage.largerWithLeaf,1) ∧
    ((advance^[2]) ((edges evenHandle,0),false)).1 = (edges full5,2) ∧
    ((advance^[2]) ((edges oddHandle,0),false)).1 = (edges full5,2) := by
  decide +kernel

set_option maxHeartbeats 1300000 in
theorem shared_fixed_core :
    close (edges evenHandle) = (edges full5,2) ∧ close (edges oddHandle) = (edges full5,2) := by
  decide +kernel

theorem handle_minima :
    minimum (edges evenHandle) = some 6 ∧ minimum (edges oddHandle) = some 6 := by
  exact ⟨by simp [minimum,shared_fixed_core.1,clique_minimum],
    by simp [minimum,shared_fixed_core.2,clique_minimum]⟩

theorem solo_loop_fixed :
    close [(7,7)] = ([(7,7)],0) ∧ close [] = ([],0) := by decide +kernel

def budgets : List Nat := List.range 9

theorem guarded_odd_handle :
    attempt (grouped oddHandle budgets 5,(oddHandle,budgets)) = some false ∧
    attempt (grouped oddHandle budgets 6,(oddHandle,budgets)) = some true := by
  have scan : normalized (oddHandle,budgets) = oddHandle := by decide
  have force : singles oddHandle = [] := by decide
  have live : residual oddHandle [] = oddHandle := by decide
  have pairs : pairOnly oddHandle = true := by decide
  have nonempty : oddHandle.any List.isEmpty = false := by decide
  have five : (grouped oddHandle budgets 5).2.2 = 5 := rfl
  have six : (grouped oddHandle budgets 6).2.2 = 6 := rfl
  constructor <;> simp [attempt,within,five,six,scan,force,live,pairs,nonempty,handle_minima.2]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Coverage
