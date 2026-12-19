import ResidualBinaryCoverProfileNative

namespace CanonicalResidual.BinaryCoverProfile.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

/-- The four rows of one phase imply the lone binary clause of the other by a chain. -/
def fixture : CNF Nat :=
  [[(0,false),(1,true),(4,false)],[(0,true),(1,false),(4,true)],
   [(0,true),(1,true),(2,true)],[(0,true),(2,false),(3,true)],[(0,true),(3,false),(4,false)]]

def pair : Banks := (ContextualBinaryPivot.withFrame (fixture,0) false,
  ContextualBinaryPivot.withFrame (fixture,0) true)

def essential : Row := [(1,true),(4,false)]

theorem raw_wide_and_old_declines :
    (BoundedPivot.summary (fixture,0)).any (fun r => r.length == 4) = true ∧
      SilentPivot.Compact.prepare fixture = fixture ∧ SilentPivot.Compact.solve fixture = none := by
  decide +kernel

theorem essential_binary_profile :
    check [] pair = false ∧ check [essential] pair = true ∧
      SilentPivot.Compact.bounded (demands (build [essential])
        (pending (build [essential]) pair.1) (pending (build [essential]) pair.2)) = true := by
  decide +kernel

theorem projection_retains_essential : ((summary (fixture,0)).getD []).contains essential = true := by
  decide +kernel

theorem fixture_decided : solve fixture = some true := by
  decide +kernel

end CanonicalResidual.BinaryCoverProfile.Controls
