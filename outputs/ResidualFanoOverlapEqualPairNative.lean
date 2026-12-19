import ResidualFanoOverlapEqualPairCommon

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder
open OppositePair (Split splits splits_poly pairRows_poly)

set_option maxHeartbeats 1750000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev K := encList N
private abbrev R := BatchBinary.encRow
private abbrev NN := encPair N N
private abbrev T := encPair N NN
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev P := encPair S N
private abbrev PS := encList P
private abbrev D := encPair N T
private abbrev O := GuardImplicationTable.encOracle
private abbrev V := encOption N
private abbrev A := encPair O V
private abbrev X := encPair A P
private abbrev I := encPair X D
private abbrev J := encPair O PS
private abbrev Y := encPair A PS
private abbrev F := encPair C PS
private abbrev U := encPair C SS

theorem equal_poly : ComputableInPolyTime equal (encPair O NN) B := by
  let base := fst O NN
  let opts := snd O NN
  let test (b : Bool) :=
    GuardImplicationTable.precedes_poly.comp
      (base.prod ((opts.fst'.prod (const (encOut := B) b)).prod
        (opts.snd'.prod (const (encOut := B) b))))
  exact bool_and' (test false) (test true)

theorem touches_poly : ComputableInPolyTime touches (encPair N (encPair N D)) B := by
  let pivot := fst N (encPair N D)
  let data := snd N (encPair N D)
  let parts := data.snd'.snd'.snd'
  exact bool_or' (bool_or' (beq pivot data.fst') (beq pivot parts.fst')) (beq pivot parts.snd')

attribute [local irreducible] equal touches in
theorem permitted_poly : ComputableInPolyTime permitted I B := by
  let q := fst X D
  let s := snd X D
  let eq := equal_poly.comp (q.fst'.fst'.prod (s.fst'.prod s.snd'.fst'))
  let chosen := q.fst'.snd'
  let pass := touches_poly.comp ((snd I N).prod (((fst I N).fst'.snd'.snd').prod (fst I N).snd'))
  have test : ComputableInPolyTime (fun q : Pick × Split =>
      (q.1.1.2).elim true (fun v => touches (v,q.1.2.2,q.2))) I B :=
    optionElimWithInput (body := fun (q : Pick × Split) v => touches (v,q.1.2.2,q.2))
      chosen (const true) pass
  exact bool_and' eq test

attribute [local irreducible] permitted splits in
theorem choose_poly : ComputableInPolyTime choose X (encOption D) :=
  findWithInput (test := fun (q : Pick) t => permitted (q,t))
    (splits_poly.comp (snd A P).fst') permitted_poly

theorem pivotNames_poly : ComputableInPolyTime pivotNames PS K :=
  optionElimWithInput (body := fun (_ : List Located) p => ScopedBinary.scope p)
    (head? P) (const []) (ScopedBinary.scope_poly.comp (snd PS P))

attribute [local irreducible] choose in
theorem accepts_poly : ComputableInPolyTime accepts (encPair J N) B := by
  let args := encPair J N
  let q := fst args P
  let p := snd args P
  let hinge := (optionSome N).comp q.snd'
  let query := (q.fst'.fst'.prod hinge).prod p
  exact allWithInput (test := fun (q : Selection × Nat) p => (choose ((q.1.1,some q.2),p)).isSome)
    (fst J N).snd' ((optionIsSome choose_poly).comp query)

attribute [local irreducible] accepts pivotNames in
theorem preferred_poly : ComputableInPolyTime preferred J (encOption N) :=
  findWithInput (test := fun (q : Selection) v => accepts (q,v))
    (pivotNames_poly.comp (snd O PS)) accepts_poly

theorem remainder_poly : ComputableInPolyTime remainder (encPair N D) C := by
  let g := fst N D
  let rest := (snd N D).snd'.snd'
  let row (b : Bool) := cons' (g.prod (const (encOut := B) b))
    (cons' (rest.fst'.prod (const (encOut := B) b))
      (cons' (rest.snd'.prod (const (encOut := B) b)) (const (encOut := R) [])))
  exact cons' (row true) (cons' (row false) (const []))

theorem factored_poly : ComputableInPolyTime factored (encPair N D) C := by
  let args := (fst N D).prod (snd N D).fst'
  exact listAppend' (pairRows_poly.comp args) remainder_poly

attribute [local irreducible] choose factored Projection.packet in
theorem fragment_poly : ComputableInPolyTime fragment X C := by
  let miss := Projection.packet_poly.comp (snd A P).fst'
  let hit := factored_poly.comp (((fst X D).snd'.snd').prod (snd X D))
  exact optionElimWithInput (body := fun (q : Pick) t => factored (q.2.2,t)) choose_poly miss hit

theorem fragments_poly : ComputableInPolyTime fragments Y C :=
  flatMapWithInput (f := fun (q : (Oracle × Option Nat) × List Located) p => fragment (q.1,p))
    (snd A PS) (fragment_poly.comp ((fst Y P).fst'.prod (snd Y P)))

attribute [local irreducible] frame fragments preferred in
theorem compile_poly : ComputableInPolyTime compile F C := by
  let b := fst C PS
  let located := snd C PS
  let cached := (GuardImplicationTable.build_poly.comp (ForcedBatch.binary_poly.comp b)).prod located
  let src := fst C J
  let info := snd C J
  let stage := (info.fst'.prod (preferred_poly.comp info)).prod info.snd'
  let render := listAppend' src (fragments_poly.comp stage)
  exact (render.comp (b.prod cached)).comp (frame_poly.prod (snd C PS))

attribute [local irreducible] catalog exterior locate compile in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have index : ComputableInPolyTime (fun f : CNF Nat => (f,catalog f)) C U :=
    (id' (encIn := C)).prod catalog_poly
  exact compile_poly.comp ((exterior_poly.prod (locate_poly.comp (snd C SS))).comp index)

attribute [local irreducible] CommonPivot.tryCommon ScopedBinary.solve in
theorem decidePrepared_poly : ComputableInPolyTime decidePrepared C (encOption B) := by
  have prefer := optionElimWithInput (body := fun (_ : CNF Nat) v => some v)
    CommonPivot.tryCommon_poly ScopedBinary.solve_poly ((optionSome B).comp (snd C B))
  exact prefer.of_enc_eq (fun f => by cases h : CommonPivot.tryCommon f <;> simp [decidePrepared,h])

attribute [local irreducible] decidePrepared prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  decidePrepared_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair
