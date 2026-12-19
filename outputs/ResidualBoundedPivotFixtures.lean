import ResidualBoundedPivotRelation
import ResidualNAEPairFree

namespace CanonicalResidual.BoundedPivot

open Cslib.Logic.PL
open NAEChain.Rewrite (pairPresent pairPresent_false_iff)

private def a : Nat := 2^80
private def b : Nat := 2^81
private def c : Nat := 2^82

private def hidden : CNF Nat :=
  [[(0,true),(a,true),(b,true)], [(0,false),(b,true),(c,true)],
   [(1,true),(a,false),(b,false)], [(1,false),(b,false),(c,false)]]

private def exposed : CNF Nat :=
  [[(a,true),(b,true),(c,true)], [(a,false),(b,false),(c,false)]]

#guard !pairPresent hidden
#guard pick hidden = some 0
#guard (reduce hidden).length = 3
#guard !pairPresent (reduce hidden)
#guard pick (reduce hidden) = some 1
#guard pairPresent (reduce (reduce hidden))
#guard prepare hidden = exposed
#guard pick exposed = none

example : NAEChain.Rewrite.TernaryPairFree hidden :=
  (pairPresent_false_iff hidden).mp (by decide)

example : (prepare hidden).Satisfiable ↔ hidden.Satisfiable := prepare_sat hidden

example (assignment : Nat → Bool) :
    (prepare hidden).eval assignment = true ↔ ∃ model : Nat → Bool,
      (∀ v ∈ (prepare hidden).vars, model v = assignment v) ∧ hidden.eval model = true :=
  prepare_exact hidden assignment

private def chain : CNF Nat :=
  NAEChain.Executable.print (NAEChain.inputs 196, 196)

private def splitRow (row : Clause Nat) (v : Nat) : CNF Nat :=
  match row with
  | [x,y,z] => [[(v,true),x,y], [(v,false),y,z]]
  | _ => [row]

private def maskedChain : CNF Nat :=
  chain.zipIdx.flatMap (fun (row,i) => splitRow row (1024+i))

private def recovered : CNF Nat := prepare maskedChain

#guard maskedChain.length = 776
#guard !pairPresent maskedChain
#guard NAEChain.Rewrite.locate maskedChain = none
#guard recovered = chain
#guard NAEChain.Rewrite.locate recovered = some (0,14)
#guard NAEChain.Rewrite.potential (NAEChain.Rewrite.rewrite recovered) + 9 =
  NAEChain.Rewrite.potential recovered

example : (NAEChain.Rewrite.rewrite recovered).Satisfiable ↔ maskedChain.Satisfiable :=
  (NAEChain.Rewrite.rewrite_sat recovered).trans (prepare_sat maskedChain)

end CanonicalResidual.BoundedPivot
