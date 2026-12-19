import ResidualPivotChainClosure
import ResidualNAEPairFree

namespace CanonicalResidual.PivotChainClosure

open Cslib.Logic.PL
open NAEChain.Rewrite (locate potential)

private def chain : CNF Nat :=
  NAEChain.Executable.print (NAEChain.inputs 196,196)

private def splitRow (row : Clause Nat) (v : Nat) : CNF Nat :=
  match row with
  | [x,y,z] => [[(v,true),x,y], [(v,false),y,z]]
  | _ => [row]

private def concealed : CNF Nat :=
  chain.zipIdx.flatMap fun (r,i) => splitRow r (1024+i)

private def afterPivots : Stage := advance^[388] (false,concealed)
private def afterChain : Stage := advance afterPivots
private def afterNewPivot : Stage := advance afterChain

#guard !NAEChain.Rewrite.pairPresent concealed
#guard locate concealed = none
#guard afterPivots = (false,chain)
#guard BoundedPivot.pick afterPivots.2 = none
#guard locate afterPivots.2 = some (0,14)
#guard afterChain.2.length = 456
#guard potential afterChain.2 + 9 = potential afterPivots.2
#guard (BoundedPivot.pick afterChain.2).isSome
#guard afterNewPivot.2.length + 1 = afterChain.2.length
#guard potential afterNewPivot.2 < potential afterChain.2

private def final : Stage := prepareState concealed

#guard advance^[16] afterChain = (false,final.2)
#guard (advance (false,final.2)).1
#guard (final.1, final.2.length, (NAEChain.Rewrite.active final.2).card) = (true,440,296)

example : fixed (prepare concealed) := prepare_fixed concealed
example : (prepare concealed).Satisfiable ↔ concealed.Satisfiable := prepare_sat concealed

-- A signed repeated boundary makes two initial moves available.
private def repeatedBoundary : Clause Nat :=
  [(0,true),(0,false)] ++ (NAEChain.inputs 194).map (fun l => (l.1+1,l.2))

private def twoMoves : CNF Nat := NAEChain.Executable.print (repeatedBoundary,196)
private def pivotFirst : CNF Nat := prepare twoMoves
private def chainFirst : CNF Nat := prepare (NAEChain.Rewrite.rewrite twoMoves)

#guard BoundedPivot.pick twoMoves = some 0
#guard locate twoMoves = some (0,14)
#guard (pivotFirst.length, potential pivotFirst, chainFirst.length, potential chainFirst) =
  (386,773,440,735)

example : fixed pivotFirst ∧ fixed chainFirst :=
  ⟨prepare_fixed _, prepare_fixed _⟩

example : pivotFirst.Satisfiable ↔ chainFirst.Satisfiable :=
  (prepare_sat _).trans ((prepare_sat _).trans (NAEChain.Rewrite.rewrite_sat _)).symm

end CanonicalResidual.PivotChainClosure
