import ResidualHornPairQuotient
import ResidualTernaryPairEvidence

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL

private def negativeBlock (p : Nat) : Clause Nat := [(p,false),(p+1,false),(p+2,false)]

private def rejects (u v : Nat) (x y : Bool) (p : Nat) : CNF Nat :=
  [[(u,!x),(v,!y),(p,true)],[(u,!x),(v,!y),(p+1,true)],[(u,!x),(v,!y),(p+2,true)],negativeBlock p]

private def first : CNF Nat := rejects 0 1 false true 10 ++ rejects 0 1 true false 20
private def last : CNF Nat := rejects 1 2 false false 30 ++ rejects 1 2 true true 40
private def source : Clause Nat := [(2,false),(100,true),(101,true)]
private def demo : CNF Nat := first ++ last ++ [source]
private def es := evidence demo

private def horn (f : CNF Nat) : Bool := f.all fun r => decide ((r.filter Prod.snd).length ≤ 1)

#guard horn (badPhase first (0,1,false) false) && horn (badPhase first (0,1,false) true)
#guard !Cslib.Complexity.HornSAT.solve (badPhase first (0,1,false) false)
#guard !Cslib.Complexity.HornSAT.solve (badPhase first (0,1,false) true)
#guard SupportBlindReduction.nativeShapeCheck demo
#guard
  let signs := TernaryPairEvidence.evidence demo
  signs.contains (0,1,true) && signs.contains (1,2,false)
#guard es.contains (0,1,false) && es.contains (1,2,true) && es.length == 2
#guard !(detects demo (0,2,true))
#guard
  let p0 := assignmentAt demo es 0
  let p1 := assignmentAt demo es 1
  let p2 := assignmentAt demo es 2
  p0.1 == p1.1 && p1.1 == p2.1 && p0.2 == p1.2 && p1.2 != p2.2
#guard (demo.length,(quotient demo).length) == (17,5)
#guard (demo.distinctVars.length,(quotient demo).distinctVars.length) == (17,15)

end CanonicalResidual.HornPair
