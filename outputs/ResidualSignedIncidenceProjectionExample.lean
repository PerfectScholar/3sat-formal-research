import ResidualSignedIncidenceProjection

namespace CanonicalResidual.TwoTerminal.SignedIncidence.Components

open Cslib.Logic.PL

def mixed : CNF Nat :=
  [[(0,true),(1,false),(3,true)],[(1,true),(2,false),(4,true)],[(2,true),(0,false),(5,true)],
    [(10,true),(11,true)],[(10,false),(12,false)]]

theorem mixed_global_matching_stalls : CanonicalResidual.TwoTerminal.SignedIncidence.run mixed = mixed := by
  decide +kernel

theorem mixed_component_projection : compile mixed = [[(11,true),(12,false)]] := by
  decide +kernel

end CanonicalResidual.TwoTerminal.SignedIncidence.Components
