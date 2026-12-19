import ResidualSemanticSupportSplitAlign
import ResidualSemanticSupportSplitOrderNative

namespace CanonicalResidual.SemanticSupport.SplitAlign

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

theorem align_poly : ComputableInPolyTime align R R := by
  let read := snd R L
  have tag : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => SplitDecode.original p.2.1)
      (encPair R L) encBool := beq (binary_mod' read.fst' (const 2)) (const 0)
  have before : ComputableInPolyTime (fun r : Clause Nat => r.filter incoming) R R :=
    filterWithInput (test := fun _ l => incoming l) id'
      (bool_and' (bool_not.comp tag) (bool_not.comp read.snd'))
  have original : ComputableInPolyTime (fun r : Clause Nat => r.filter fun l => SplitDecode.original l.1) R R :=
    filterWithInput (test := fun _ (l : Literal Nat) => SplitDecode.original l.1) id' tag
  have after : ComputableInPolyTime (fun r : Clause Nat => r.filter outgoing) R R :=
    filterWithInput (test := fun _ l => outgoing l) id' (bool_and' (bool_not.comp tag) read.snd')
  exact listAppend' (listAppend' before original) after

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  SplitOrder.attempt_poly.comp (map align_poly)

end CanonicalResidual.SemanticSupport.SplitAlign
