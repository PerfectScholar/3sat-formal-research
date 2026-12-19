import ResidualFanoOverlapPhaseCofactor

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev T := encPair N (encPair N N)
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev PS := encList (encPair S N)
private abbrev F := encPair C PS
private abbrev E := encList (encPair L R)
private abbrev Q := encPair (encPair C R) E
private abbrev X := encPair Q L
private abbrev V := encPair R B
private abbrev W := encPair L V
private abbrev H := encPair C SS

theorem plant_poly : ComputableInPolyTime plant X Q := by
  let p := fst Q L
  let pin := cons' (cons' (snd Q L) (const [])) (const [])
  exact ((listAppend' p.fst'.fst' pin).prod p.fst'.snd').prod p.snd'

attribute [local irreducible] plant close basis in
theorem tested_poly : ComputableInPolyTime tested X C :=
  basis_poly.comp (plant_poly.prod (close_poly.comp plant_poly))

attribute [local irreducible] plant close basis TwoSAT.solve in
theorem explore_poly : ComputableInPolyTime explore X V := by
  let both := (id' (encIn := Q)).prod close_poly
  let record := (snd Q R).prod (TwoSAT.computableInPolyTime_solve.comp basis_poly)
  exact record.comp (both.comp plant_poly)

theorem emit_poly : ComputableInPolyTime emit W C := by
  let key := fst L V
  let neg : ComputableInPolyTime (fun q : Literal Nat × Result => q.1.negate) W L :=
    key.fst'.prod (bool_not.comp key.snd')
  let result := snd L V
  let clause := cons' (neg.comp (fst W L)) (cons' (snd W L) (const []))
  have links : ComputableInPolyTime (fun q : Literal Nat × Result => q.2.1.map (fun m => [q.1.negate,m])) W C :=
    mapWithInput (f := fun (q : Literal Nat × Result) (m : Literal Nat) => [q.1.negate,m]) result.fst' clause
  let rejected := cons' (cons' neg (const [])) (const [])
  exact result.snd'.ite links rejected

attribute [local irreducible] explore emit in
theorem trial_poly : ComputableInPolyTime trial X C :=
  emit_poly.comp ((snd Q L).prod explore_poly)

attribute [local irreducible] trial in
theorem learn_poly : ComputableInPolyTime learn Q C := by
  have query := (fst Q L).prod (snd Q L)
  exact flatMapWithInput (f := fun (p : Plan) l => trial (p,l))
    ((fst (encPair C R) E).snd') (trial_poly.comp query)
    
attribute [local irreducible] frame plan learn in
theorem augment_poly : ComputableInPolyTime augment F F := by
  let located := snd C PS
  let fb := frame_poly.prod located
  let learned := learn_poly.comp (plan_poly.comp fb)
  exact (listAppend' (fst C PS) learned).prod located

attribute [local irreducible] Feedback.resolve augment in
theorem resolve_poly : ComputableInPolyTime resolve F C :=
  Feedback.resolve_poly.comp augment_poly

attribute [local irreducible] catalog exterior locate resolve in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have layout : ComputableInPolyTime (fun f : CNF Nat => (f,catalog f)) C H :=
    (id' (encIn := C)).prod catalog_poly
  exact resolve_poly.comp ((exterior_poly.prod (locate_poly.comp (snd C SS))).comp layout)

attribute [local irreducible] decideSubstituted prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  decideSubstituted_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor
