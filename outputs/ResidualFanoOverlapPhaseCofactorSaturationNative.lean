import ResidualFanoOverlapPhaseCofactorSaturationSound

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder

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
private abbrev V := encPair R B
private abbrev W := encPair Q C
private abbrev H := encPair C SS

private theorem neg_poly : ComputableInPolyTime (fun l : Literal Nat => l.negate) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem links_poly :
    ComputableInPolyTime (fun q : Literal Nat × Clause Nat => q.2.map (fun m => [q.1.negate,m]))
      (encPair L R) C := by
  let ctx := encPair L R
  let pivot := (fst ctx L).fst'
  let mark := snd ctx L
  exact mapWithInput (f := fun (p : Literal Nat × Clause Nat) m => [p.1.negate,m])
    (snd L R) (cons' (neg_poly.comp pivot) (cons' mark (const [])))

theorem candidates_poly : ComputableInPolyTime candidates (encPair L R) C := by
  let rejected := cons' (neg_poly.comp (fst L R)) (const [])
  exact cons' rejected links_poly

theorem inventory_poly : ComputableInPolyTime inventory R C :=
  flatMapWithInput (f := fun (keys : Clause Nat) l => candidates (l,keys)) id'
    (candidates_poly.comp ((snd R L).prod (fst R L)))

theorem setup_poly : ComputableInPolyTime setup Q W :=
  id'.prod (inventory_poly.comp ((fst (encPair C R) E).snd'))

theorem extend_poly : ComputableInPolyTime extend W Q := by
  let p := fst Q C
  exact ((listAppend' p.fst'.fst' (snd Q C)).prod p.fst'.snd').prod p.snd'

theorem emission_poly : ComputableInPolyTime emission (encPair L V) C := by
  let seed := fst L V
  let ans := snd L V
  let implied := links_poly.comp (seed.prod ans.fst')
  let reject := cons' (neg_poly.comp seed) (const [])
  exact ans.snd'.ite implied (cons' reject implied)

attribute [local irreducible] explore emission in
theorem discover_poly : ComputableInPolyTime discover Q C := by
  let pivot := snd Q L
  let out := explore_poly.comp ((fst Q L).prod pivot)
  exact flatMapWithInput (f := fun (p : Plan) l => emission (l,explore (p,l)))
    ((fst (encPair C R) E).snd') (emission_poly.comp (pivot.prod out))

theorem merge_poly : ComputableInPolyTime merge (encPair C (encPair C C)) C := by
  let ctx := encPair C (encPair C C)
  let input := fst ctx R
  let row := snd ctx R
  exact filterWithInput (test := fun (q : CNF Nat × (CNF Nat × CNF Nat)) r =>
    q.2.1.contains r || q.2.2.contains r) (fst C (encPair C C))
    (bool_or' (contains input.snd'.fst' row) (contains input.snd'.snd' row))

attribute [local irreducible] merge extend discover in
theorem tick_poly :
    ComputableInPolyTime (fun q : Workspace × State => tick q.1 q.2) (encPair W C) C := by
  let w := fst W C
  let state := snd W C
  let next := discover_poly.comp (extend_poly.comp (w.fst'.prod state))
  exact merge_poly.comp (w.snd'.prod (state.prod next))

theorem run_poly : ComputableInPolyTime run W C := by
  let bound := snd Q C
  exact (iterateWith_spec (step := tick) (id' (encIn := W)) ((length_list R).comp bound)
    (const (encOut := C) []) tick_poly
    (fun w _ s => (C s).length ≤ (C w.2).length)
    (fun w => length_encList_sublist R (List.nil_sublist w.2))
    (fun w _ state _ _ => length_encList_sublist R (tick_bounded w state))
    (size := fun w => (C w.2).length) bound.polyBounded_length (fun _ _ _ _ h => h)).1

theorem saturate_poly : ComputableInPolyTime saturate Q C :=
  run_poly.comp setup_poly

attribute [local irreducible] frame plan saturate in
theorem augment_poly : ComputableInPolyTime augment F F := by
  let located := snd C PS
  let facts := saturate_poly.comp (plan_poly.comp (frame_poly.prod located))
  exact (listAppend' (fst C PS) facts).prod located

attribute [local irreducible] Feedback.resolve augment in
theorem resolve_poly : ComputableInPolyTime resolve F C :=
  Feedback.resolve_poly.comp augment_poly

attribute [local irreducible] catalog exterior locate resolve in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have both : ComputableInPolyTime (fun f : CNF Nat => (f,catalog f)) C H :=
    (id' (encIn := C)).prod catalog_poly
  exact resolve_poly.comp ((exterior_poly.prod (locate_poly.comp (snd C SS))).comp both)

attribute [local irreducible] decideSubstituted prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  decideSubstituted_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation
