import ResidualColourNeighbourhoodBoundaryNAEAffineGuideBalancedSectionsDecision

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open ConditionedComponents (assess)
open PhaseJoin.AffineClauseLearning (pin)

set_option maxRecDepth 29500
set_option maxHeartbeats 54000000

private def line (n : Nat) : Formula :=
  (List.range n).map (fun i => [(i,true),(i+1,true),(20+i,true)])

private def path : Board := Propagation.init (line 7)

theorem recursive_path :
    choose path = some 3 ∧ ConditionedComponents.leaf 0 path = none ∧
    assess 0 1 path = none ∧
    spec 0 2 path = none ∧
    run 0 path = some true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem pure_path_uses_balanced_entry : preprocess 0 (line 7) = true ∧ solve 0 1 (line 7) = some true := by
  have fixed : Propagation.round path = path := by decide +kernel
  have state : Propagation.close (Propagation.init (line 7)) = path := by
    change (Propagation.round^[path.2.length]) path = path
    rw [Function.iterate_fixed fixed]
  have short : FiveBoundary.widthCheck (line 7) = true := by decide +kernel
  have pass : preprocess 0 (line 7) = true := by
    simp [preprocess,state,short,recursive_path.2.2.2.2]
  exact ⟨pass,by simp [solve,pass]⟩

private def tethered : Board :=
  (⟨[0,7],false⟩ :: path.1,path.2)

theorem affine_tie_changes_separator :
    qualifies path (cutFor path 3) = true ∧
    qualifies tethered (cutFor tethered 3) = false := by
  exact ⟨by decide +kernel,by decide +kernel⟩

private def denied : Board :=
  (((List.range 8).map fun x => pin (x,false)) ++ path.1,path.2)

theorem exact_false_on_chart :
    XORSAT.solve denied.1 = true ∧ ConditionedComponents.leaf 0 denied = none ∧
    run 0 denied = some false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

#eval (choose path,assess 0 1 path,spec 0 2 path,run 0 path,
  ((boards (cutFor path 3).1).map (fun b => b.2.length)).mergeSort,
  ((boards (cutFor path 3).2).map (fun b => b.2.length)).mergeSort,
  qualifies tethered (cutFor tethered 3),run 0 denied,(program 0 path).length)

#print axioms recursive_path
#print axioms pure_path_uses_balanced_entry
#print axioms affine_tie_changes_separator
#print axioms exact_false_on_chart

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
