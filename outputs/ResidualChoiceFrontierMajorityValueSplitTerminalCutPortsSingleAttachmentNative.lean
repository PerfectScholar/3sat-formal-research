import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsSingleAttachment

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.SingleAttachment

open SignedSharing (encForm)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev K := encList N
private abbrev Q := encPair encForm E

theorem removable_poly : ComputableInPolyTime removable Q K := by
  let q := fst Q N
  let a := snd Q N
  have gather := Bundle.gathered_poly.comp (q.prod (a.prod a))
  exact flatMapWithInput (f := fun (q : Query) x => Bundle.gathered q (x,x)) Closure.keys_poly gather

theorem reduce_poly : ComputableInPolyTime reduce Q Q := by
  let f := fst encForm E
  let pins := snd encForm E
  have keep := exterior_poly.comp (f.prod removable_poly)
  exact (Closure.cleaned_poly.comp keep).prod pins

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.SingleAttachment
