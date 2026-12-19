import ResidualFanoOverlapOppositePairClosureSound

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder
open Feedback (Base)

set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev NN := encPair N N
private abbrev T := encPair N NN
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev P := encPair S N
private abbrev PS := encList P
private abbrev D := encPair N T
private abbrev E := encPair P D
private abbrev V := encList E
private abbrev F := encPair C PS
private abbrev W := encPair C V
private abbrev X := encPair W V
private abbrev O := GuardImplicationTable.encOracle
private abbrev H := encPair C SS

theorem options_poly : ComputableInPolyTime options P V :=
  mapWithInput (f := fun (p : Located) (sp : Split) => (p,sp)) (splits_poly.comp (fst S N))
    ((fst P D).prod (snd P D))

theorem inventory_poly : ComputableInPolyTime inventory PS V :=
  NAE.listFlatMap_poly options_poly

theorem setup_poly : ComputableInPolyTime setup F W :=
  frame_poly.prod (inventory_poly.comp (snd C PS))

theorem facts_poly : ComputableInPolyTime facts V C :=
  NAE.listFlatMap_poly (reduced_poly.comp (((fst P D).snd').prod (snd P D)))

theorem current_poly : ComputableInPolyTime current W C :=
  listAppend' (fst C V) (facts_poly.comp (snd C V))

theorem admits_poly : ComputableInPolyTime admits (encPair O E) B :=
  opposite_poly.comp ((fst O E).prod (((snd O E).snd'.fst').prod (snd O E).snd'.snd'.fst'))

attribute [local irreducible] admits current in
theorem step_poly : ComputableInPolyTime (fun q : Workspace × State => step q.1 q.2) X V := by
  let w := fst W V
  let state := snd W V
  let table := GuardImplicationTable.build_poly.comp (ForcedBatch.binary_poly.comp
    (current_poly.comp (w.fst'.prod state)))
  let inputs := encPair X O
  let view := fst inputs E
  let e := snd inputs E
  let scan := (fst X O).fst'.snd'
  let prior := contains view.fst'.snd' e
  let new := admits_poly.comp (view.snd'.prod e)
  have applyTable : ComputableInPolyTime
      (fun q : (Workspace × State) × GuardImplicationTable.Oracle =>
        q.1.1.2.filter (fun k => q.1.2.contains k || admits (q.2,k))) inputs V :=
    filterWithInput (test := fun (q : (Workspace × State) × GuardImplicationTable.Oracle) k =>
      q.1.2.contains k || admits (q.2,k)) scan (bool_or' prior new)
  exact applyTable.comp ((id' (encIn := X)).prod table)

theorem close_poly : ComputableInPolyTime close W V := by
  let key := snd C V
  exact (iterateWith_spec (step := step) (id' (encIn := W)) ((length_list E).comp key)
    (const (encOut := V) []) step_poly
    (fun w _ s => (V s).length ≤ (V w.2).length)
    (fun w => length_encList_sublist E (List.nil_sublist w.2))
    (fun w _ s _ _ => length_encList_sublist E (step_bounded w s))
    (size := fun w => (V w.2).length) key.polyBounded_length (fun _ _ _ _ h => h)).1

theorem pending_poly : ComputableInPolyTime pending (encPair PS V) PS := by
  let before := fst PS V
  let finished := (map (fst P D)).comp (snd PS V)
  let args := encPair PS PS
  have removeDone : ComputableInPolyTime
      (fun q : List Located × List Located => q.1.filter (fun p => !q.2.contains p)) args PS :=
    filterWithInput (test := fun (q : List Located × List Located) p => !q.2.contains p)
      (fst PS PS) (bool_not.comp (contains (fst args P).snd' (snd args P)))
  exact removeDone.comp (before.prod finished)

attribute [local irreducible] current pending Projection.packet in
theorem finish_poly : ComputableInPolyTime finish (encPair F V) C := by
  let base := fst F V
  let learned := snd F V
  let rest := pending_poly.comp (base.snd'.prod learned)
  let packets := NAE.listFlatMap_poly (Projection.packet_poly.comp (fst S N))
  exact listAppend' (current_poly.comp (base.fst'.prod learned)) (packets.comp rest)

attribute [local irreducible] setup close finish in
theorem compile_poly : ComputableInPolyTime compile F C := by
  let q := fst W PS
  let live := snd W PS
  let combine := (q.fst'.prod live).prod (close_poly.comp q)
  exact (finish_poly.comp combine).comp (setup_poly.prod (snd C PS))

attribute [local irreducible] compile catalog exterior locate in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have both : ComputableInPolyTime (fun f : CNF Nat => (f,catalog f)) C H :=
    (id' (encIn := C)).prod catalog_poly
  exact compile_poly.comp ((exterior_poly.prod (locate_poly.comp (snd C SS))).comp both)

attribute [local irreducible] decidePrepared prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  decidePrepared_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Closure
