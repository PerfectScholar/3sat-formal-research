import ResidualSemanticPivotFactorNative
import ModThreeMixedDemandRawBarrier

namespace CanonicalResidual.SemanticPivotFactor.Replay

open Cslib.Logic.PL
open ModThreeDense.MixedMasks.Relative

set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

def source : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(2,true)],
    [(0,false),(1,true),(3,true)],[(0,false),(1,true),(3,false)],[(0,false),(4,true)]]

def reject : CNF Nat := source ++ [[(1,false)]]

private def expected : CNF Nat :=
  [[(1,true)],[(1,true),(3,true)],[(1,true),(3,false)],[(2,true),(4,true)]]

theorem no_syntactic_shared : ProjectionWidth.SharedProduct.shared (phases (source,0)) = [] := by
  decide +kernel

theorem unaffordable_unfactored : (BoundedPivot.summary (source,0)).length = 6 ∧
    (BoundedPivot.localRows (source,0)).length = 5 := by
  decide +kernel

theorem semantic_reduction : price (factor (phases (source,0))) = 4 ∧
    tryPivot (source,0) = some expected := by
  decide +kernel

theorem old_raw_controls : DemandFunction.solve (DemandRawImage.reduceRaw source) = none ∧
    DemandFunction.solve (DemandRawImage.reduceRaw reject) = none :=
  ⟨DemandRawImage.reduceRaw_unresolved _,DemandRawImage.reduceRaw_unresolved _⟩

theorem signed_controls : solveSource source = some true ∧ solveSource reject = some false := by
  decide +kernel

def linearControl : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,true),(3,false),(4,false)],[(0,true),(5,false),(6,false)],
    [(1,true),(3,true),(5,true)],[(1,true),(4,true),(6,true)],[(2,true),(3,true),(6,true)],
    [(2,true),(4,true),(5,true)]]

theorem linear_control_stays : pick (signed linearControl) = none := by
  decide +kernel

theorem linear_control_unresolved : solveSource linearControl = none := by
  have fixed : step (signed linearControl) = signed linearControl := by simp [step,linear_control_stays]
  have ready : prepare (signed linearControl) = signed linearControl := Function.iterate_fixed fixed _
  have wide : withinThree linearControl = true := by decide +kernel
  have signedWide : withinThree (signed linearControl) = true := by decide +kernel
  have notThin : thin (signed linearControl) = false := by decide +kernel
  simp [solveSource,wide,solve,signedWide,ready,notThin]

theorem linear_control_sat : linearControl.Satisfiable :=
  ⟨fun i => !([0,3,5] : List Nat).contains i,by decide +kernel⟩

end CanonicalResidual.SemanticPivotFactor.Replay
