import ResidualLinearPacketSyndromePositiveTarget
import ReplaySyndromeCutKernel1661

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.Replay

def positiveSample : Menus := sample.map fun m => ((m.1.1,true),(m.2.1,true))

theorem signed_recovery :
    let q := Closure.closed positiveSample
    q.1 = targetFromBlocks q.1.length q.2 := by
  apply positive_target_from_blocks
  · decide +kernel
  · unfold PositiveMenus
    decide +kernel

#eval
  let q := Closure.closed positiveSample
  ((Closure.staged positiveSample).1, q.1, q.2.length, targetFromBlocks q.1.length q.2)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.Replay
