import ResidualScopeGuardComponentEntry
import ResidualChoiceBundleComponentsNative
import ResidualScopeExteriorGuardGroupsSAT

/-! Fixed-polynomial recognition, component discovery, projection and SAT verdict. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (encFamily)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components (Cell components components_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev W := encPair R R
private abbrev T := encList W
private abbrev TS := encList T
private abbrev Q := encPair C K
private abbrev CS := encList C
private abbrev O := encOption B

private theorem empty_poly : ComputableInPolyTime (fun r : Clause Nat => r.isEmpty) R B :=
  (decide_eq' (id' (encIn := R)) (const [])).of_enc_eq (fun r => by cases r <;> rfl)

theorem keys_poly : ComputableInPolyTime keys T C := by
  let first := map (fst R R)
  exact (AutarkyProfile.dedup_poly R).comp ((filter (bool_not.comp empty_poly)).comp first)

private theorem guards_poly : ComputableInPolyTime (fun p : Block × CNF Nat => guards p.1 p.2) (encPair T C) C := by
  let ctx := encPair T C
  let row := (snd ctx W).fst'
  let sel := fst ctx W
  have marked := bool_or' (empty_poly.comp row) (contains sel.snd' row)
  have kept := filterWithInput (test := fun (p : Block × CNF Nat) (r : Row) =>
    r.1.isEmpty || p.2.contains r.1) (fst T C) marked
  exact (map (snd R R)).comp kept

private theorem menu_poly : ComputableInPolyTime menu C CS := by
  have first := listTakeWithInput (id' (encIn := C)) (const (encOut := U) 1)
  have tail := listDropWithInput (id' (encIn := C)) (const (encOut := U) 1)
  have second := listTakeWithInput tail (const (encOut := U) 1)
  have last := listAppend' first second
  have all := cons' (const (encOut := C) []) (cons' first (cons' second (cons' last (const []))))
  exact (AutarkyProfile.dedup_poly C).comp all

private theorem flatten_poly : ComputableInPolyTime (List.flatten (α := Literal Nat)) C R :=
  (flatMapWithInput (f := fun (_ : CNF Nat) (r : Clause Nat) => r) id' (snd C R)).of_enc_eq
    (fun rs => by simp [List.flatMap_def])

private theorem emit_poly : ComputableInPolyTime (fun p : Block × CNF Nat => emit p.1 p.2) (encPair T C) C := by
  let solve := TwoSAT.computableInPolyTime_solve.comp guards_poly
  let rejected := cons' (flatten_poly.comp (snd T C)) (const [])
  exact solve.ite (const []) rejected

theorem projection_poly : ComputableInPolyTime projection T C :=
  flatMapWithInput (f := fun (b : Block) opts => emit b opts) (menu_poly.comp keys_poly) emit_poly

private theorem eligibleCheck_poly : ComputableInPolyTime eligibleCheck T B := by
  let short := unary_le' ((length_list R).comp keys_poly) (const 2)
  exact bool_and' short (GuardGroups.guardNarrow_poly.comp (map (snd R R)))

theorem splitRows_poly : ComputableInPolyTime splitRows Q T := by
  let ctx := encPair Q R
  let l := (snd ctx L).fst'
  let marked := contains (fst ctx L).fst'.snd' l
  have near := filterWithInput (test := fun (p : Query × Clause Nat) l => p.1.2.contains l.1)
    (snd Q R) marked
  have far := filterWithInput (test := fun (p : Query × Clause Nat) l => !p.1.2.contains l.1)
    (snd Q R) (bool_not.comp marked)
  exact mapWithInput (f := fun (q : Query) r => (inner q.2 r,outer q.2 r)) (fst C K) (near.prod far)

private theorem outsideRows_poly : ComputableInPolyTime outsideRows T T :=
  filter (bool_not.comp (empty_poly.comp (snd R R)))

private theorem insideRows_poly : ComputableInPolyTime insideRows T C :=
  (map (fst R R)).comp (filter (empty_poly.comp (snd R R)))

private abbrev ColorEnc := encSum encNat ConflictTransversal.encVertex
private abbrev GroupEnc := encPair U (encOption U)
private abbrev Resource := encList ColorEnc
private abbrev At := encPair GroupEnc (encList Resource)
private abbrev Indexed := encPair W U
private abbrev Families := encList encFamily

private theorem tag_poly : ComputableInPolyTime tag Indexed At := by
  have label := (snd W U).prod (const (encOut := encOption U) none)
  have color := (sumInl encNat ConflictTransversal.encVertex).comp (fst N B)
  have listed := (map color).comp (fst W U).snd'
  exact label.prod (cons' listed (const []))

private theorem tags_poly : ComputableInPolyTime tags T encFamily := (map tag_poly).comp (zipIdx W)

private theorem read_poly : ComputableInPolyTime (fun p : Block × Cell => read p.1 p.2) (encPair T At) W :=
  listGetDWithInput (fst T At) (snd T At).fst'.fst' ([],[])

private theorem readBlock_poly : ComputableInPolyTime (fun p : Block × List Cell => p.2.map (read p.1))
    (encPair T encFamily) T := by
  have args := (fst (encPair T encFamily) At).fst'.prod (snd (encPair T encFamily) At)
  exact mapWithInput (f := fun (p : Block × List Cell) c => read p.1 c) (snd T encFamily)
    (read_poly.comp args)

set_option maxHeartbeats 650000 in
theorem splitComponents_poly : ComputableInPolyTime splitComponents T TS := by
  have packed := (id' (encIn := T)).prod (components_poly.comp tags_poly)
  let ctx := encPair T Families
  have arg := (fst ctx encFamily).fst'.prod (snd ctx encFamily)
  have decoded := mapWithInput (f := fun (p : Block × List (List Cell)) cs => cs.map (read p.1))
    (snd T Families) (readBlock_poly.comp arg)
  exact (decoded.comp packed).of_enc_eq (fun _ => rfl)

private abbrev Plan := encPair C TS

set_option maxHeartbeats 650000 in
theorem run_poly : ComputableInPolyTime run Q O := by
  have source := (insideRows_poly.prod (splitComponents_poly.comp outsideRows_poly)).comp splitRows_poly
  have check := allWithInput (test := fun (_ : CNF Nat × List Block) b => eligibleCheck b)
    (snd C TS) (eligibleCheck_poly.comp (snd Plan T))
  have emitted := flatMapWithInput (f := fun (_ : CNF Nat × List Block) b => projection b)
    (snd C TS) (projection_poly.comp (snd Plan T))
  have solve := GuardGroups.finishBinary_poly.comp (listAppend' (fst C TS) emitted)
  exact ((check.ite solve (const none)).comp source).of_enc_eq (fun _ => rfl)

end CanonicalResidual.PinSummary.ExteriorScope.GuardComponents
