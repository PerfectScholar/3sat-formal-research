import ResidualTwoPinChoiceGuardedContractionNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction

open Cslib.Logic.PL

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

private def sourceTest : Sources := ([[(10,true),(11,true),(12,true)]],[],[])

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def sample : CNF Nat := ((Copies.compile sourceTest).relabel rename).reverse

private def name (s : Slot) : Nat := rename (visit (0,s))

private def offHead : Pins := [(name .left,true),(name .right,true),(name (.head 0),false)]

private def forcedTail : Pins :=
  [(name (.tail 0),true),(name (.orig 11),false),(name (.orig 12),false)]

private def canStayOff : Pins := [(name .left,true),(name .right,false),(name (.head 0),false)]

#eval (sample.length,sample.distinctVars.length,(prepare (sample,[])).map
  (fun g => (g.length,g.distinctVars.length)))
#eval (solveQuery (sample,offHead),solveQuery (sample,forcedTail),solveQuery (sample,canStayOff))
#eval solveBatch (sample,[offHead,forcedTail,canStayOff])

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction
