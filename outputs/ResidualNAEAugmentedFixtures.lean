import ResidualNAEAugmentedBatch
import ResidualNAEClosureFixtures

/-! A reordered original row and redundant rows exercise the local binary operations. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

private def validBinary : Clause Nat := [(4,true),(4,false)]
private def validTernary : Clause Nat := [(1,true),(1,false),(2,true)]
private def reordered := (fano.getD 0 []).reverse

#guard (LocalBinary.tryRow [[(4,true)],validBinary] reordered).isNone
#guard (LocalBinary.tryRow [[(4,false)],validBinary] reordered).isNone
#guard (BatchBinary.run ([validBinary],[reordered,validTernary])).isNone
#guard (BatchBinary.run ([validBinary],[validTernary,validTernary.reverse])).isSome

end CanonicalResidual.NAE
