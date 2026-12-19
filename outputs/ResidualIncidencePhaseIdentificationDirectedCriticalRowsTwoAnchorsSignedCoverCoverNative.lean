import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCover
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle)

set_option maxRecDepth 19500
set_option maxHeartbeats 3400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev Gs := encList (encPair L encOracle)
private abbrev Ns := encList N
private abbrev A := encPair N N
private abbrev I := encPair N A
private abbrev X := encPair B B
private abbrev W := encPair X X
private abbrev Wd := encList W
private abbrev M := encPair W W
private abbrev S := encPair W B
private abbrev Ss := encList S
private abbrev C := encPair N Ss
private abbrev Cs := encList C
private abbrev E := encPair N S
private abbrev Es := encList E

private theorem filterMap_poly {α β γ : Type} {Γ : γ ↪ List Bool}
    {A : α ↪ List Bool} {D : β ↪ List Bool} {items : γ → List α} {f : γ → α → Option β}
    (scan : ComputableInPolyTime items Γ (encList A))
    (choice : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair Γ A) (encOption D)) :
    ComputableInPolyTime (fun x => (items x).filterMap (f x)) Γ (encList D) := by
  let flatten := optionElimWithInput (body := fun (_ : γ × α) b => [b]) choice (const [])
    (cons' (snd (encPair Γ A) D) (const (encOut := encList D) []))
  have one : ComputableInPolyTime (fun p : γ × α => (f p.1 p.2).toList) (encPair Γ A) (encList D) :=
    flatten.of_enc_eq (fun p => by cases f p.1 p.2 <;> rfl)
  exact (flatMapWithInput (f := fun x a => (f x a).toList) scan one).of_enc_eq (fun _ => by
    rw [List.filterMap_eq_flatMap_toList])

private theorem flipped_poly : ComputableInPolyTime (fun w => orient w true) W W := by
  let left := fst X X
  let right := snd X X
  exact ((bool_not.comp left.fst').prod (bool_not.comp left.snd')).prod
    ((bool_not.comp right.fst').prod (bool_not.comp right.snd'))

attribute [local irreducible] orient fits in
private theorem offer_poly :
    ComputableInPolyTime (fun p : Masks × Word => offer p.1 p.2) (encPair M W) (encOption S) := by
  let key := snd M W
  let m := fst M W
  let pos := fits_poly.comp (m.prod key)
  let neg := fits_poly.comp (m.prod (flipped_poly.comp key))
  exact pos.ite ((optionSome S).comp (key.prod (const false)))
    (neg.ite ((optionSome S).comp (key.prod (const true))) (const none))

attribute [local irreducible] admissible masks offer keys in
private theorem options_poly :
    ComputableInPolyTime (fun p : (List Report × Anchors) × Nat => options p.1.1 p.1.2 p.2)
      (encPair (encPair Gs A) N) Ss := by
  let source := fst (encPair Gs A) N
  let ix := (snd (encPair Gs A) N).prod source.snd'
  let required := masks_poly.comp (source.fst'.prod ix)
  let adapt (m : Masks) (k : Word) := offer m k
  let all := filterMap_poly (f := adapt) (const (encOut := Wd) keys) offer_poly
  exact (admissible_poly.comp ix).ite (all.comp required) (const [])

private theorem nonempty_poly :
    ComputableInPolyTime (fun r : Card => !r.2.isEmpty) C B := by
  let lengths := (length_list S).comp (snd N Ss)
  exact (unary_lt' (const 0) lengths).of_enc_eq (fun r => by obtain ⟨n,l⟩ := r; cases l <;> rfl)

attribute [local irreducible] options in
theorem cards_poly :
    ComputableInPolyTime (fun p : (List Report × List Nat) × Anchors => cards p.1.1 p.1.2 p.2)
      (encPair (encPair Gs Ns) A) Cs := by
  let job := encPair (encPair Gs Ns) A
  let src := fst job N
  let v := snd job N
  let ready := options_poly.comp ((src.fst'.fst'.prod src.snd').prod v)
  let make (p : (List Report × List Nat) × Anchors) (v : Nat) := (v,options p.1.1 p.2 v)
  have prompt : ComputableInPolyTime (fun p : ((List Report × List Nat) × Anchors) × Nat => make p.1 p.2)
      (encPair job N) C := v.prod ready
  exact (filter nonempty_poly).comp (mapWithInput (f := make) (fst (encPair Gs Ns) A).snd' prompt)

private theorem wordMem_poly :
    ComputableInPolyTime (fun p : List Word × Word => p.1.contains p.2) (encPair Wd W) B := by
  let base := encPair Wd W
  let query := (fst base W).snd'
  let test := beq query (snd base W)
  let scan := anyWithInput (test := fun (p : List Word × Word) w => p.2 == w) (fst Wd W) test
  exact scan.of_enc_eq (fun _ => by rw [List.contains_eq_any_beq])

private theorem cell_poly :
    ComputableInPolyTime (fun p : List Word × Slot => p.1.contains p.2.1) (encPair Wd S) B :=
  wordMem_poly.comp ((fst Wd S).prod (snd Wd S).fst')

private theorem oneCard_poly :
    ComputableInPolyTime (fun p : List Word × Card => p.2.2.any fun s => p.1.contains s.1)
      (encPair Wd C) B := by
  let base := encPair Wd C
  let time : ComputableInPolyTime (fun p : (List Word × Card) × Slot => p.1.1.contains p.2.1)
      (encPair base S) B := cell_poly.comp ((fst base S).fst'.prod (snd base S))
  exact anyWithInput (test := fun (p : List Word × Card) s => p.1.contains s.1)
    (snd Wd C).snd' time

private theorem covers_poly :
    ComputableInPolyTime (fun p : List Card × List Word => covers p.1 p.2) (encPair Cs Wd) B := by
  let base := encPair Cs Wd
  let test (p : List Card × List Word) (r : Card) := r.2.any fun s => p.2.contains s.1
  have time : ComputableInPolyTime (fun p : (List Card × List Word) × Card => test p.1 p.2)
      (encPair base C) B := oneCard_poly.comp ((fst base C).snd'.prod (snd base C))
  exact allWithInput (test := test) (fst Cs Wd) time

attribute [local irreducible] catalogue covers in
theorem minimum_poly : ComputableInPolyTime minimum Cs Wd := by
  let search := findWithInput (test := covers) (const (encOut := encList Wd) catalogue) covers_poly
  exact optionGetDWithInput search (const keys)

private theorem select_poly :
    ComputableInPolyTime (fun p : List Word × Card => select p.1 p.2) (encPair Wd C) (encOption E) := by
  let base := encPair Wd C
  let check : ComputableInPolyTime (fun p : (List Word × Card) × Slot => p.1.1.contains p.2.1)
      (encPair base S) B := cell_poly.comp ((fst base S).fst'.prod (snd base S))
  let found := findWithInput (test := fun (p : List Word × Card) s => p.1.contains s.1) (snd Wd C).snd' check
  exact optionMapWithInput (f := fun (p : List Word × Card) s => (p.2.1,s))
    found ((fst base S).snd'.fst'.prod (snd base S))

attribute [local irreducible] select in
theorem assign_poly :
    ComputableInPolyTime (fun p : List Card × List Word => assign p.1 p.2) (encPair Cs Wd) Es := by
  let base := encPair Cs Wd
  let time : ComputableInPolyTime (fun p : (List Card × List Word) × Card => select p.1.2 p.2)
      (encPair base C) (encOption E) := select_poly.comp ((fst base C).snd'.prod (snd base C))
  exact filterMap_poly (f := fun (p : List Card × List Word) r => select p.2 r) (fst Cs Wd) time

#print axioms cards_poly
#print axioms minimum_poly
#print axioms assign_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover
