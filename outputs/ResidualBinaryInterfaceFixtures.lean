import ResidualBinaryInterfaceCycle
import ResidualPivotChainIncidence
import ResidualUniformAutarky

namespace CanonicalResidual.BinaryInterface

open Cslib.Logic.PL
open OddCycle (formula frame region)

private def live : CNF Nat := formula 4
private def expected : CNF Nat := frame ++ [[(0,true),(1,true)]]

#guard !NAEChain.Rewrite.pairPresent live
#guard BoundedPivot.pick live = none
#guard NAEChain.Rewrite.locate live = none
#guard UniformAutarky.step live true = live
#guard UniformAutarky.step live false = live
#guard accepts (formula 1) (region 1)
#guard summarize (formula 1) (region 1) = [[(0,true),(1,true)]]
#guard (step (formula 1)).length = 11
#guard (live.length, expected.length) = (28,11)

-- The summary rules out a model of the external frame.
#guard frame.eval (fun v => decide (2 ≤ v))
#guard !(expected.eval (fun v => decide (2 ≤ v)))

example : replace (formula 64) (region 64) = expected :=
  OddCycle.replace_cycle (by decide)

example : replace live (region 4) = expected :=
  OddCycle.replace_cycle (by decide)

example : (step live).Satisfiable ↔ live.Satisfiable := step_sat live

end CanonicalResidual.BinaryInterface
