import ResidualLinearPacketSyndrome
import ReplayLinearPacketForestSelection1644

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Replay

open ForestSelect.Replay (densePositive denseNegative)

set_option maxHeartbeats 6300000
set_option maxRecDepth 21400

private def columns (ms : Menus) : List (List Word) :=
  ms.map fun m => (choices m).map (charge (Batch.fullBoard ms))

private def stateCounts (ms : Menus) : List Nat :=
  ms.tails.map fun rest => (frontier (Batch.fullBoard ms) rest).length

theorem dense_same_columns : columns densePositive = columns denseNegative := rfl

theorem dense_opposed_targets :
    target (Batch.fullBoard densePositive) densePositive ≠
      target (Batch.fullBoard denseNegative) denseNegative := by
  decide +kernel

theorem dense_syndrome_positive : attempt 10000 densePositive = some true := by
  decide +kernel

theorem dense_syndrome_negative : attempt 10000 denseNegative = some false := by
  decide +kernel

theorem dense_low_cap_refuses :
    attempt 4 densePositive = none ∧ attempt 4 denseNegative = none := by
  decide +kernel

#eval (target (Batch.fullBoard densePositive) densePositive,
  target (Batch.fullBoard denseNegative) denseNegative,stateCounts densePositive,stateCounts denseNegative)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Replay

