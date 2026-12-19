import ResidualConditionalHornPortConflict
import ResidualConditionalHornRegionalNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 19500
set_option maxHeartbeats 1350000
attribute [local irreducible] ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C R
private abbrev O := encOption encBool

private theorem without_poly :
    ComputableInPolyTime (fun p : List Lit × Lit => without p.1 p.2) (encPair R L) R := by
  let input := encPair R L
  let candidate := snd input L
  let target := (fst input L).snd'
  exact filterWithInput (test := fun (p : List Lit × Lit) k => k != p.2)
    (fst R L) (bool_not.comp (beq candidate target))

attribute [local irreducible] CNF.restrictList Regional.decideRegion in
private theorem probe_poly : ComputableInPolyTime (fun p : Rows × List Lit => probe p.1 p.2) P O :=
  Regional.decide_region_poly.comp SemanticSupport.FloodClosure.restrictList_poly

attribute [local irreducible] without probe in
private theorem drop_poly :
    ComputableInPolyTime (fun p : (Rows × List Lit) × Lit => dropIfImpossible p.1.1 p.1.2 p.2)
      (encPair P L) R := by
  let input := fst P L
  let fewer := without_poly.comp (input.snd'.prod (snd P L))
  let decision := probe_poly.comp (input.fst'.prod fewer)
  exact (beq decision (const (encOut := O) (some false))).ite fewer input.snd'

attribute [local irreducible] dropIfImpossible probe in
theorem explain_poly :
    ComputableInPolyTime (fun p : Rows × List Lit => explain p.1 p.2) P (encOption R) := by
  let scan := snd C R
  have prune : ComputableInPolyTime (fun p : Rows × List Lit => p.2.foldl (dropIfImpossible p.1) p.2) P R :=
    foldlWith_of_bounded_growth (step := dropIfImpossible) (fst C R) scan scan drop_poly
      (growth := fun _ => 0) (PolyBounded.const 0)
      (fun p cur v _ => by simpa only [Nat.add_zero] using length_encList_sublist L (drop_sublist p.1 cur v))
  let found := beq probe_poly (const (encOut := O) (some false))
  exact found.ite ((optionSome R).comp prune) (const none)

#print axioms explain_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts
