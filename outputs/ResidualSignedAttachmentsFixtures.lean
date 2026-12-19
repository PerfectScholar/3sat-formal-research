import ResidualSignedAttachmentsNative
import ResidualSignedAttachmentsRecovery

namespace CanonicalResidual.SignedAttachments

open Cslib.Logic.PL

private def a : Nat := 2^80
private def b : Nat := 2^96
private def c : Nat := 2^112
private def d : Nat := 2^128

private def source : CNF Nat :=
  [[(a,true),(b,true),(c,true)], [(a,true),(b,true),(d,true)],
   [(a,false),(c,false),(d,false)], [(b,false),(c,false),(d,false)]]

private def attached : CNF Nat := attach source
private def expected : CNF Nat := source.relabel sourceName

#guard attached.length = 44
#guard attached.distinctVars.length = 24
#guard SupportBlindReduction.nativeShapeCheck attached
#guard !NAEChain.Rewrite.pairPresent attached
#guard BoundedPivot.pick attached = none
#guard NAEChain.Rewrite.locate attached = none
#guard PivotChainClosure.prepare attached = attached
#guard UniformAutarky.step attached true = expected
#guard UniformAutarky.step attached false = expected

private def rearrange (f : CNF Nat) : CNF Nat :=
  (f.relabel (fun v => 97*v+1)).reverse.map List.reverse

private def rearranged : CNF Nat := rearrange attached

#guard BoundedPivot.pick rearranged = none
#guard NAEChain.Rewrite.locate rearranged = none
#guard UniformAutarky.step rearranged true = rearrange expected

example : (UniformAutarky.step attached true).Perm
    ((UniformAutarky.step source true).relabel sourceName).dedup :=
  recover_perm source true

example (assignment : Nat → Bool) :
    source.eval assignment = true ↔ ∃ model : Nat → Bool,
      (∀ v, model (sourceName v) = assignment v) ∧ attached.eval model = true :=
  attach_exact source assignment

end CanonicalResidual.SignedAttachments
