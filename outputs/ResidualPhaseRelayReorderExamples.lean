import ResidualPhaseRelayReorder
import ResidualPhaseRelayChain

namespace CanonicalResidual.ProjectionWidth.RelayReorder

open Cslib.Logic.PL

private def shuffledRoot : Clause Nat := [(2,true),(0,true),(1,true)]

private def shuffled : CNF Nat :=
  [[(7,true),(3,false),(8,true)],[(4,true),(1,false)],[(13,false)],[(12,true),(5,false),(11,true)],
    shuffledRoot,[(3,true),(0,false)],[(10,true),(9,true),(4,false)],[(5,true),(2,false)]]

theorem finds_shuffled_relay :
    RelayChain.pick shuffled = none ∧ pick shuffled = some shuffledRoot ∧
    advance shuffled =
      [[(12,true),(11,true),(2,true)],[(2,false),(7,true),(5,true)],[(5,false),(8,true),(0,true)],
        [(0,false),(10,true),(9,true)],[(13,false)]] := by
  decide +kernel

theorem rejects_external_use : pick (shuffled ++ [[(15,true),(0,true)]]) = none := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.RelayReorder

#print axioms CanonicalResidual.ProjectionWidth.RelayReorder.finds_shuffled_relay
#print axioms CanonicalResidual.ProjectionWidth.RelayReorder.rejects_external_use
