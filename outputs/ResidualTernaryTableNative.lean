import ResidualTernaryTable
import ResidualConsequenceClosureNative
import ResidualJointPhaseHullNative

/-! Deterministic polynomial time on the native binary encoding, for each fixed support cap. -/
namespace CanonicalResidual.TernaryTable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open JointPhaseCover (Phases)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encPhases := encList encCNF
private abbrev encSample := encList encNat
private abbrev encTable := encList encSample

theorem support_poly : ComputableInPolyTime support encPhases encSample :=
  (AutarkyProfile.dedup_poly encNat).comp
    ((map (fst encNat encBool)).comp JointPhaseHull.vocabulary_poly)

theorem samples_poly (k : Nat) :
    ComputableInPolyTime (samples k) encSample encTable := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let arg := encPair encSample encNat
    have tailSamples := ih.comp (tail (encA := encNat))
    have extend : ComputableInPolyTime
        (fun p : (Sample × Nat) × Sample => [p.2,p.1.2 :: p.2])
        (encPair arg encSample) encTable := by
      let s := snd arg encSample
      let v := (fst arg encSample).snd'
      exact cons' s (cons' (cons' v s) (const []))
    have add : ComputableInPolyTime
        (fun p : Sample × Nat => (samples k p.1.tail).flatMap fun s => [s,p.2 :: s]) arg encTable :=
      flatMapWithInput (tailSamples.comp (fst encSample encNat)) extend
    have run := optionElimWithInput
      (body := fun vs v => (samples k vs.tail).flatMap fun s => [s,v :: s])
      (ComputableInPolyTime.head? encNat) (const ([[]] : Table)) add
    exact run.of_enc_eq (fun vs => by cases vs <;> rfl)

theorem phaseSat_poly :
    ComputableInPolyTime (fun p : Phases × Sample => phaseSat p.1 p.2)
      (encPair encPhases encSample) encBool := by
  let arg := encPair encPhases encSample
  let testArg := encPair arg encCNF
  have eval : ComputableInPolyTime
      (fun p : (Phases × Sample) × CNF Nat => p.2.eval (assignment p.1.2)) testArg encBool :=
    CNF.computableInPolyTime_eval (snd arg encCNF)
      (contains (fst testArg encNat).fst'.snd' (snd testArg encNat))
  exact anyWithInput (fst encPhases encSample) eval

private theorem accepts_poly :
    ComputableInPolyTime (fun p : Table × Clause Nat => accepts p.1 p.2)
      (encPair encTable encRow) encBool := by
  let arg := encPair encTable encRow
  let testArg := encPair arg encSample
  have eval : ComputableInPolyTime
      (fun p : (Table × Clause Nat) × Sample => p.1.2.eval (assignment p.2)) testArg encBool :=
    Clause.computableInPolyTime_eval (fst arg encSample).snd'
      (contains (fst testArg encNat).snd' (snd testArg encNat))
  exact allWithInput (fst encTable encRow) eval

private theorem rejects_poly :
    ComputableInPolyTime (fun p : Table × CNF Nat => rejects p.1 p.2)
      (encPair encTable encCNF) encBool := by
  let arg := encPair encTable encCNF
  let testArg := encPair arg encSample
  have eval : ComputableInPolyTime
      (fun p : (Table × CNF Nat) × Sample => p.1.2.eval (assignment p.2)) testArg encBool :=
    CNF.computableInPolyTime_eval (fst arg encSample).snd'
      (contains (fst testArg encNat).snd' (snd testArg encNat))
  exact allWithInput (fst encTable encCNF) (bool_not.comp eval)

private theorem positives_poly :
    ComputableInPolyTime (fun p : Phases × Table => positives p.1 p.2)
      (encPair encPhases encTable) encTable :=
  filterWithInput (snd encPhases encTable)
    (phaseSat_poly.comp ((fst (encPair encPhases encTable) encSample).fst'.prod
      (snd (encPair encPhases encTable) encSample)))

private theorem negatives_poly :
    ComputableInPolyTime (fun p : Phases × Table => negatives p.1 p.2)
      (encPair encPhases encTable) encTable :=
  filterWithInput (snd encPhases encTable)
    (bool_not.comp (phaseSat_poly.comp ((fst (encPair encPhases encTable) encSample).fst'.prod
      (snd (encPair encPhases encTable) encSample))))

private theorem candidates_poly : ComputableInPolyTime candidates encPhases encCNF :=
  (ConsequenceClosure.shortWords_poly encLit 3).comp JointPhaseHull.vocabulary_poly

private theorem hull_poly :
    ComputableInPolyTime (fun p : Phases × Table => hull p.1 p.2)
      (encPair encPhases encTable) encCNF := by
  let arg := encPair encPhases encTable
  exact filterWithInput (candidates_poly.comp (fst encPhases encTable))
    (accepts_poly.comp ((positives_poly.comp (fst arg encRow)).prod (snd arg encRow)))

private theorem reduceStep_poly :
    ComputableInPolyTime
      (fun p : (Table × CNF Nat) × Clause Nat => reduceStep p.1.1 p.1.2 p.2)
      (encPair (encPair encTable encCNF) encRow) encCNF := by
  let ctx := fst (encPair encTable encCNF) encRow
  let next := snd (encPair encTable encCNF) encRow
  have cut := BinaryBasis.without_poly.comp (ctx.snd'.prod next)
  have test := rejects_poly.comp (ctx.fst'.prod cut)
  exact test.ite cut ctx.snd'

theorem reduce_poly :
    ComputableInPolyTime (fun p : Table × CNF Nat => reduce p.1 p.2)
      (encPair encTable encCNF) encCNF := by
  let rows := snd encTable encCNF
  exact (foldlWith_spec (encL := encList encRow) (step := reduceStep)
    (fst encTable encCNF) rows rows reduceStep_poly
    (fun p _ g => g.Sublist p.2) (fun _ => List.Sublist.refl _)
    (fun _ _ g r _ sub => (reduceStep_sublist _ g r).trans sub) rows.polyBounded_length
    (fun _ _ _ _ h => BinaryBasis.sublist_encoding h)).1

set_option maxHeartbeats 900000 in
theorem checked_poly (k : Nat) :
    ComputableInPolyTime (checked k) encPhases (encOption encCNF) := by
  let table := (samples_poly k).comp support_poly
  let source := (id' (encIn := encPhases)).prod table
  let data := (negatives_poly.comp source).prod (hull_poly.comp source)
  let clean := map (AutarkyProfile.dedup_poly encLit)
  have result := (optionSome encCNF).comp (clean.comp (reduce_poly.comp data))
  have test := rejects_poly.comp data
  have cap := unary_le' ((length_list encNat).comp support_poly) (const k)
  apply (cap.ite (test.ite result (const none)) (const none)).of_enc_eq
  intro fs
  simp only [checked,Function.comp_apply,decide_eq_true_eq]

end CanonicalResidual.TernaryTable

#print axioms CanonicalResidual.TernaryTable.checked_poly
