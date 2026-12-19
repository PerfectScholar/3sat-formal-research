import ResidualUnatePhaseWidthSummary
import ResidualTernaryTableNative

namespace CanonicalResidual.ProjectionWidth.Unate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryTable (Sample)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encSample := encList encNat
abbrev encPhases := encPair encCNF encCNF
private abbrev encQuery := encPair encPhases encRow
private abbrev encReq := encPair encQuery encSample

private theorem flip_poly : ComputableInPolyTime flip encLit encLit :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem consistent_poly : ComputableInPolyTime consistent encRow encBool := by
  exact bool_not.comp (anyWithInput id'
    (contains (fst encRow encLit) (flip_poly.comp (snd encRow encLit))))

private theorem units_poly : ComputableInPolyTime units encCNF encRow :=
  (flatten encLit).comp (filter (beq (length_list encLit) (const 1)))

private theorem incident_poly : ComputableInPolyTime
    (fun q : CNF Nat × Literal Nat => incident q.1 q.2) (encPair encCNF encLit) encRow := by
  let arg := encPair encCNF encLit
  let part := encPair arg encRow
  have retain := filterWithInput (test := fun (p : CNF Nat × Literal Nat) r => r.contains p.2) (fst encCNF encLit)
    (contains (snd arg encRow) (fst arg encRow).snd')
  have remove : ComputableInPolyTime
      (fun q : (CNF Nat × Literal Nat) × Clause Nat => q.2.filter (· != q.1.2))
      part encRow :=
    filterWithInput (snd arg encRow) (bool_not.comp (beq (snd part encLit) (fst part encLit).fst'.snd'))
  exact (flatten encLit).comp (mapWithInput retain remove)

theorem requirements_poly : ComputableInPolyTime (fun q : Query × Sample => req q.1 q.2)
    encReq encRow := by
  let q := fst encQuery encSample
  let p := q.fst'
  let l := snd encReq encLit
  let ctx := fst encReq encLit
  let board := ctx.fst'.fst'
  have choose := contains ctx.snd' l.fst'
  have side := choose.ite board.snd' board.fst'
  have oneGroup : ComputableInPolyTime (fun w : (Query × Sample) × Literal Nat =>
      incident (if TernaryTable.assignment w.1.2 w.2.1 then w.1.1.1.2 else w.1.1.1.1) w.2)
      (encPair encReq encLit) encRow := incident_poly.comp (side.prod l)
  have picked := flatMapWithInput
    (f := fun (w : Query × Sample) (l : Literal Nat) =>
      incident (if TernaryTable.assignment w.2 l.1 then w.1.1.2 else w.1.1.1) l)
    q.snd' oneGroup
  have pins := (map flip_poly).comp q.snd'
  have left := units_poly.comp p.fst'
  have right := units_poly.comp p.snd'
  have made := listAppend' (listAppend' (listAppend' pins left) right) picked
  exact made.of_enc_eq (fun _ => rfl)

private theorem choices_poly : ComputableInPolyTime choices encRow (encList encSample) :=
  (TernaryTable.samples_poly 4).comp ((AutarkyProfile.dedup_poly encNat).comp (map (fst encNat encBool)))

theorem possible_poly : ComputableInPolyTime possible encQuery encBool :=
  anyWithInput (choices_poly.comp (snd encPhases encRow)) (consistent_poly.comp requirements_poly)

private theorem pairSize_poly : ComputableInPolyTime (fun r : Clause Nat => r.length == 2) encRow encBool :=
  beq (length_list encLit) (const 2)

theorem hasHole_poly : ComputableInPolyTime hasHole encPhases encBool := by
  let er := encPair encPhases encRow
  let first := fst er encRow
  let row := snd er encRow
  have pins := listAppend' first.snd' row
  have joins := possible_poly.comp (first.fst'.prod pins)
  have onRight : ComputableInPolyTime (fun q : Phases × Clause Nat =>
      q.1.2.any (fun s => (s.length == 2) && possible (q.1, q.2 ++ s))) er encBool :=
    anyWithInput (fst encPhases encRow).snd' (bool_and' (pairSize_poly.comp row) joins)
  have pairs := anyWithInput (test := fun (p : Phases) r =>
    (r.length == 2) && p.2.any (fun s => (s.length == 2) && possible (p,r ++ s))) (fst encCNF encCNF)
    (bool_and' (pairSize_poly.comp (snd encPhases encRow)) onRight)
  have a := bool_not.comp (contains (fst encCNF encCNF) (const []))
  have b := bool_not.comp (contains (snd encCNF encCNF) (const []))
  exact bool_and' (bool_and' a b) pairs

theorem shortPair_poly : ComputableInPolyTime (fun q : Clause Nat × Clause Nat => shortPair q.1 q.2)
    (encPair encRow encRow) encBool := by
  let q := encPair encRow encRow
  have short := unary_lt' (length_list encLit) (const 2)
  have shared := anyWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l)
    (fst encRow encRow) (contains (fst q encLit).snd' (snd q encLit))
  exact bool_or' (bool_or' (short.comp (fst encRow encRow)) (short.comp (snd encRow encRow))) shared

theorem emit_poly : ComputableInPolyTime emit encPhases encCNF := by
  let q := encPair encPhases encRow
  let r := (fst q encRow).snd'
  let s := snd q encRow
  let both := r.prod s
  have rows : ComputableInPolyTime
      (fun q : Phases × Clause Nat => q.1.2.filter (shortPair q.2)) q encCNF :=
    filterWithInput (fst encPhases encRow).snd' (shortPair_poly.comp both)
  have picked : ComputableInPolyTime (fun q : Phases × Clause Nat =>
      (q.1.2.filter (shortPair q.2)).map (fun s => (q.2 ++ s).dedup)) q encCNF :=
    mapWithInput rows ((AutarkyProfile.dedup_poly encLit).comp (listAppend' r s))
  exact flatMapWithInput (fst encCNF encCNF) picked

private theorem normalize_poly : ComputableInPolyTime normalize encPhases encPhases := by
  have one := map (AutarkyProfile.dedup_poly encLit)
  exact (one.comp (fst encCNF encCNF)).prod (one.comp (snd encCNF encCNF))

private theorem eligible_poly : ComputableInPolyTime eligible encPhases encBool := by
  let left := fst encCNF encCNF
  let right := snd encCNF encCNF
  have signs := consistent_poly.comp (flatten encLit)
  let small := computableInPolyTime_all_length_le 2
  exact bool_and' (bool_and' (bool_and' (signs.comp left) (signs.comp right)) (small.comp left)) (small.comp right)

theorem recognize_poly : ComputableInPolyTime recognize encPhases (encOption encBool) :=
  (eligible_poly.ite ((optionSome encBool).comp (bool_not.comp hasHole_poly)) (const none)).comp normalize_poly

theorem summarize_poly : ComputableInPolyTime summarize encPhases (encOption encCNF) :=
  ((bool_and' eligible_poly (bool_not.comp hasHole_poly)).ite
    ((optionSome encCNF).comp emit_poly) (const none)).comp normalize_poly

theorem projectAt_poly : ComputableInPolyTime projectAt (encPair encCNF encNat) (encOption encCNF) := by
  let inp := encPair encCNF encNat
  have both : ComputableInPolyTime localPhases inp encPhases :=
    (BoundedPivot.phase_poly false).prod (BoundedPivot.phase_poly true)
  have ends := (fst encCNF encNat).prod ((snd encCNF encNat).prod (snd encCNF encNat))
  have outside := PairProjection.outsideRows_poly.comp ends
  have combine := (optionSome encCNF).comp
    (listAppend' (outside.comp (fst inp encCNF)) (snd inp encCNF))
  have mapped := optionElimWithInput (body := fun p f => some (BoundedPivot.outsideRows p ++ f))
    (summarize_poly.comp both) (const none) combine
  exact mapped.of_enc_eq (fun p => by cases hit : summarize (localPhases p) <;> simp [projectAt, hit])

end CanonicalResidual.ProjectionWidth.Unate

#print axioms CanonicalResidual.ProjectionWidth.Unate.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.Unate.summarize_poly
#print axioms CanonicalResidual.ProjectionWidth.Unate.projectAt_poly
