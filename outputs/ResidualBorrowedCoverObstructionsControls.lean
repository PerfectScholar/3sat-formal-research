import ResidualBorrowedCoverObstructionsSolver
import ResidualBorrowedCoverResourcesControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport

set_option maxRecDepth 19500
set_option maxHeartbeats 2400000

def openFour : Rows := twoGroups ++
  [[(1,false),(4,false)],[(2,false),(4,false)],[(2,false),(5,false)]]

def shiftedOpenFour : Rows := openFour.map (fun row => row.map fun l => (l.1 + 6,l.2))

def coupledOpenFours : Rows := openFour ++ shiftedOpenFour ++ [[(3,false),(9,false)]]

theorem open_four_repairs :
    ready openFour = false ∧
      ((witness (collisions openFour) (pool openFour)).map List.length = some 4) ∧
      (tryResidual openFour).isSome = true := by decide +kernel

theorem coupled_obstructions_limit_one_name :
    coupledOpenFours.eval (fun v => [3,6,8,12].contains v) = true ∧
      (tryResidual coupledOpenFours).isSome = false := by decide +kernel

theorem coupled_obstructions_no_single_repair (v : Nat) (color : Pick → Pick) :
    ¬ ChoiceMatching.Scheme (collisions coupledOpenFours) (erase (pool coupledOpenFours) v) color := by
  intro rep
  let table := collisions coupledOpenFours
  let picks := pool coupledOpenFours
  have noCandidate : (candidateNames table picks).any (erasesToClass table picks) = false := by decide +kernel
  have witnessFound : (witness table picks).isSome = true := by decide +kernel
  cases look : witness table picks with
  | none => simp [look] at witnessFound
  | some path =>
    have onPath := every_one_variable_repair_hits look color rep
    have offered : v ∈ candidateNames table picks := by simpa [candidateNames,look] using onPath
    have approved : erasesToClass table picks v = true := ChoiceMatching.discovers_scheme rep
    have checked := List.any_eq_true.mpr ⟨v,offered,approved⟩
    rw [noCandidate] at checked
    contradiction

def rawControl : Rows := globalResourceControl ++
  [[(11,true),(7,true),(8,true)],[(5,true),(7,true),(8,true)],[(5,true),(10,true),(8,true)]]

def controlCatalog : Catalog := selected (prepare rawControl) 1

def controlSelector : Rows := query rawControl controlCatalog 1

def pinnedReduction : Option Rows := offer (prepare rawControl) 1

set_option maxHeartbeats 0 in
theorem pinned_selector_recovered :
    recoverResources controlSelector (pivots controlSelector) = none ∧
      ((witness (collisions (tidy controlSelector.unitPropagate))
        (pool (tidy controlSelector.unitPropagate))).map List.length).isSome = true ∧
      (recoverObstruction controlSelector (pivots controlSelector)).isSome = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem pinned_selector_reduces :
    pinnedReduction.isSome = true ∧ (nextObstruction rawControl).isSome = true := by decide +kernel

#print axioms open_four_repairs
#print axioms coupled_obstructions_limit_one_name
#print axioms coupled_obstructions_no_single_repair
#print axioms pinned_selector_recovered
#print axioms pinned_selector_reduces

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions
