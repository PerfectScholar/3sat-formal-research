import ResidualHornPairSaturation
import SupportBlindNative

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL Cslib.Complexity

private def rejectsPhase (u v : Nat) (x y : Bool) (p : Nat) : CNF Nat :=
  [[(u,!x),(v,!y),(p,true)],[(u,!x),(v,!y),(p+1,true)],[(u,!x),(v,!y),(p+2,true)],
    [(p,false),(p+1,false),(p+2,false)]]

private def equates (u v p : Nat) : CNF Nat :=
  rejectsPhase u v false true p ++ rejectsPhase u v true false (p+3)

private def triggered (t : Nat) : CNF Nat :=
  [[(t,false),(0,true),(1,true)],[(t,false),(0,false),(2,false)]]

private def cascade : CNF Nat :=
  equates 0 1 20 ++ equates 1 2 30 ++
  [[(3,true),(4,false),(5,true)],[(3,false),(4,true),(6,true)]] ++
  triggered 5 ++ triggered 6 ++ [[(4,true),(100,false),(101,true)]]

private def first := next (cascade,false)
private def second := next first

#guard SupportBlindReduction.nativeShapeCheck cascade
#guard (evidence cascade).contains (0,1,false) && (evidence cascade).contains (1,2,false)
#guard !(detects cascade (3,4,false))
#guard !(detects (quotient cascade) (3,4,false))
#guard detects first.1 (3,4,false)
#guard ([cascade,first.1,second.1].map (fun f => (f.numVars,f.length))) ==
  [(21,23),(19,11),(17,9)]
#guard run cascade == second.1
#guard evidence (run cascade) == []

private def big : Nat := 2^256
private def grows : CNF Nat :=
  equates big 1 20 ++ List.replicate 32 [(1,true),(100,true),(101,false)]

#guard (next (grows,false)).1.numVars < grows.numVars
#guard ((encCNF grows).length,(encCNF (next (grows,false)).1).length) == (17944,70670)

end CanonicalResidual.HornPair
