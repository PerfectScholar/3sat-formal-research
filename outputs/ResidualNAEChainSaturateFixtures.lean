import ResidualNAEChainFixedBridge

namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL

private def exterior : Clause Nat := inputs 196
private def outerBlock : CNF Nat := Executable.print (exterior,196)
private def innerBlock : CNF Nat := Executable.print (exterior,5000)

private def interrupted : CNF Nat := outerBlock.take 2 ++ innerBlock ++ outerBlock.drop 2
private def first := advance (false,interrupted)
private def second := advance first

#guard locate interrupted = some (2,14)
#guard locate first.2 = some (0,14)
#guard first.2.take 388 = outerBlock
#guard second.2.length = interrupted.length + 136
#guard potential first.2 + 9 = potential interrupted
#guard potential second.2 + 9 = potential first.2

example : locate (prepare interrupted) = none := prepare_fixed interrupted

private def tiny : CNF Nat := [[(2^80,true),(2^81,false),(2^82,true)]]

#guard (prepareState tiny).1
#guard prepare tiny = tiny
#guard advance (true,tiny) = (true,tiny)

end CanonicalResidual.NAEChain.Rewrite
