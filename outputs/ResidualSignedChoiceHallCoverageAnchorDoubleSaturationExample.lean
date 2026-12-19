import ResidualSignedChoiceHallCoverageAnchorDoubleSaturationNative

/-! A second shared learning round can decide a core the first round leaves wide. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases

open Cslib.Logic.PL

def feedback : CNF Nat :=
  [[(0,true),(2,true),(3,false)],[(1,true),(2,false),(3,false)],
   [(2,true),(3,false),(4,true)],[(0,true),(1,false),(4,false)],
   [(1,false),(3,false),(4,false)],[(0,false),(3,false),(4,false)],
   [(1,true),(2,true),(3,true)],[(1,true),(2,false),(3,true)]]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 7000000 in
theorem feedback_rounds :
    PureSweep.prepare feedback = feedback ∧ extract feedback = [] ∧
    decidePrepared (reduce feedback) = none ∧
    decidePrepared (reduce (reduce feedback)) = some true ∧
    decidePrepared (stabilize feedback) = some true := by
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
