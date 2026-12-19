import ResidualParallelProjection
import ResidualRegionalComposition
import ResidualBatchSeparatorSchedule

/-! Shared terminals compose constraints without a global phase enumeration. -/
namespace CanonicalResidual.ParallelProjection

open Cslib.Logic.PL

private def equalityArm (x y u : Nat) (equal : Bool) : CNF Nat :=
  [[(x,false),(y,equal),(u,true)],[(x,false),(y,equal),(u,false)],
    [(x,true),(y,!equal),(u,true)],[(x,true),(y,!equal),(u,false)]]

private def pair (equal : Bool) : Presentation :=
  (equalityArm 0 1 2 true ++ equalityArm 0 1 3 equal,
    [((0,1),[2]),((0,1),[3])])

#guard layoutOK 1 (pair false)
#guard (project 1 (pair false)).length = 4
#guard tryBinary 1 (pair false) = some false
#guard tryBinary 1 (pair true) = some true
#guard tryBinary 0 (pair true) = none
#guard tryBinary 1 ((pair true).1,[((0,1),[2]),((1,0),[2]),((0,1),[3])]) = none
#guard tryBinary 1 ([[(0,true),(1,true),(4,true)]] ++ (pair true).1,(pair true).2) = none

private def chain (n : Nat) : Presentation :=
  ((List.range n).flatMap (fun i => equalityArm i (i+1) (n+1+i) true),
    (List.range n).map (fun i => ((i,i+1),[n+1+i])))

#guard layoutOK 1 (chain 8)
#guard (project 1 (chain 8)).length = 16
#guard TwoTerminal.bits.length * (chain 8).2.length = 32
#guard (Finset.range 9).powerset.card = 512
#guard BatchSeparators.regionalPhaseCount (encode (chain 2).1) (Finset.range 3) = 8

private def ternaryInterface : CNF Nat :=
  [[(0,true),(1,true),(3,true)],[(3,false),(2,true)]]

#guard tryBinary 1 (ternaryInterface,[((0,1),[3])]) = none
#guard BatchSeparators.regionalProjection (BatchSeparators.solve 0 0) (encode ternaryInterface) {0,1,2} =
  ({{(0,true),(1,true),(2,true)}} : Key)

end CanonicalResidual.ParallelProjection
