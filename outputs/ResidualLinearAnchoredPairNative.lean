import ResidualLinearAnchoredPairLearning

namespace CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.PairProbe

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth ProjectionWidth.RelativeBorder
open PhaseSubclause (removeLiteral)
open LinearPivotUnitBinary (pins incident_poly touches_poly)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover (base)

set_option maxHeartbeats 850000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev A := encPair C R
private abbrev S := encPair A C
private abbrev X := encPair S L
private abbrev B := encBool

theorem outside_poly : ComputableInPolyTime outside A C := by
  let row := snd A R
  let scope := (fst A R).snd'
  let outsideAnchor := bool_not.comp (touches_poly.comp (scope.prod row))
  let wide := unary_lt' (const 2) ((length_list L).comp row)
  exact filterWithInput (test := fun (p : CNF Nat × Row) r => !LinearPivotUnitBinary.touches (p.2,r) && 2 < r.length)
    (fst C R) (bool_and' outsideAnchor wide)

theorem prepare_poly : ComputableInPolyTime prepare A S :=
  (incident_poly.prod (snd C R)).prod outside_poly

private theorem pins_poly : ComputableInPolyTime pins (encPair R L) R :=
  cons' (snd R L) ((map Learn.flip_poly).comp Learn.without_poly)

theorem frame_poly : ComputableInPolyTime frame X (encPair C C) := by
  let scope := fst S L
  let r := scope.fst'.snd'
  let l := snd S L
  let signed := pins_poly.comp (r.prod l)
  let query := scope.fst'.fst'.prod signed
  let restrict := SemanticSupport.FloodClosure.restrictList_poly.comp query
  let short : ComputableInPolyTime base C C := filter (unary_le' (length_list L) (const 2))
  exact (short.comp restrict).prod scope.snd'

attribute [local irreducible] frame blocks ComputableInPolyTime in
theorem probes_poly : ComputableInPolyTime probes S R :=
  filterWithInput (test := fun c l => blocks (frame (c,l))) (fst A C).snd' (blocks_poly.comp frame_poly)

attribute [local irreducible] prepare probes ComputableInPolyTime in
theorem learnAt_poly : ComputableInPolyTime learnAt A C := by
  let r := snd C R
  let good := beq ((length_list L).comp r) (const (encOut := encUnary) 3)
  let selected := probes_poly.comp prepare_poly
  have remove : ComputableInPolyTime (fun p : (CNF Nat × Row) × Literal Nat => removeLiteral p.1.2 p.2)
      (encPair A L) R := Learn.without_poly.comp ((fst A L).snd'.prod (snd A L))
  let each := mapWithInput (f := fun p l => removeLiteral p.2 l) selected remove
  exact good.ite each (const [])

theorem learned_poly : ComputableInPolyTime learned C C :=
  flatMapWithInput (f := fun f r => learnAt (f,r)) id' learnAt_poly

theorem enrich_poly : ComputableInPolyTime enrich C C := listAppend' id' learned_poly

def resolve (f : CNF Nat) : Option Bool := LinearPivotUnitBinary.finish (enrich f)

theorem resolve_exact {f : CNF Nat} {b : Bool} (hit : resolve f = some b) :
    b = true ↔ f.Satisfiable :=
  (LinearPivotUnitBinary.finish_exact hit).trans (exists_congr fun a => by rw [enrich_model])

theorem resolve_poly : ComputableInPolyTime resolve C (encOption B) :=
  LinearPivotUnitBinary.finish_poly.comp enrich_poly

end CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.PairProbe
