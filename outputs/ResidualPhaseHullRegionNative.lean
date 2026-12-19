import ResidualPhaseHullRegionRun

namespace CanonicalResidual.ProjectionWidth.HullRegion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Region specification forbidden bits)

private abbrev C := encCNF
private abbrev Q := encPair (encPair encNat encNat) (encList encNat)
private abbrev I := encPair C Q
private abbrev B := encPair encBool encBool
private abbrev E := encPair B (encOption encBool)
private abbrev T := encList E
private abbrev O := encOption C

set_option maxHeartbeats 1150000
attribute [local irreducible] HullSplit.solve

theorem phaseAnswers_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => phaseAnswers p.1 p.2) I T := by
  have out : ComputableInPolyTime (fun p : (CNF Nat × Region) × (Bool × Bool) =>
      (p.2,HullSplit.solve (specification p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2))) (encPair I B) E :=
    (snd I B).prod (HullSplit.solve_poly.comp TwoTerminal.specification_poly)
  exact mapWithInput (f := fun (p : CNF Nat × Region) (b : Bool × Bool) =>
    (b,HullSplit.solve (specification p.1 p.2.1 p.2.2 b.1 b.2)))
    (const (encIn := I) (encOut := encList B) bits) out

theorem read_poly :
    ComputableInPolyTime (fun p : Region × Answers => read p.1 p.2) (encPair Q T) O := by
  let A := encPair Q T
  let table := snd Q T
  have ready := allWithInput (test := fun (_ : Region × Answers) item => item.2.isSome) table
    (optionIsSome (snd A E).snd')
  have negatives := filterWithInput (test := fun (_ : Region × Answers) item => item.2 == some false)
    table (beq (snd A E).snd' (const (some false)))
  let border := (fst A E).fst'.fst'
  let phase := (snd A E).fst'
  have first := border.fst'.prod (bool_not.comp phase.fst')
  have last := border.snd'.prod (bool_not.comp phase.snd')
  have emit : ComputableInPolyTime (fun p : (Region × Answers) × ((Bool × Bool) × Option Bool) =>
      forbidden p.1.1.1 p.2.1) (encPair A E) BatchBinary.encRow :=
    cons' first (cons' last (const []))
  have formula := mapWithInput (f := fun (p : Region × Answers) (item : (Bool × Bool) × Option Bool) =>
      forbidden p.1.1 item.1)
    negatives emit
  exact ready.ite ((optionSome C).comp formula) (const none)

theorem summarize_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => summarize p.1 p.2) I O :=
  read_poly.comp ((snd C Q).prod phaseAnswers_poly)

private theorem eligible_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => eligible p.1 p.2) I encBool := by
  let names := (CNF.computableInPolyTime_distinctVars encNat).comp (fst C Q)
  let ends := (snd C Q).fst'
  exact bool_and' (bool_and' TwoTerminal.checkLayout_poly
    (contains names ends.fst')) (contains names ends.snd')

private theorem cap_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Region) × CNF Nat => cap p.1.1 p.1.2 p.2)
      (encPair I C) O := by
  let request := fst I C
  have outside := TwoTerminal.outsideRows_poly.comp (request.fst'.prod request.snd'.snd')
  have out := listAppend' outside (snd I C)
  have bits := encoding_length C
  have within := unary_le' (bits.comp out) (bits.comp request.fst')
  exact ite_decide within ((optionSome C).comp out) (const none)

theorem attempt_poly : ComputableInPolyTime (fun p : CNF Nat × Region => attempt p.1 p.2) I O := by
  have readOnce := optionElimWithInput (body := fun p g => cap p.1 p.2 g)
    summarize_poly (const none) cap_poly
  apply (eligible_poly.ite readOnce (const none)).of_enc_eq
  rintro ⟨f,q⟩
  cases h : eligible f q <;> cases table : summarize f q <;> simp [attempt,h,table]

attribute [local irreducible] attempt summarize read

theorem offers_poly : ComputableInPolyTime offers C (encList O) :=
  mapWithInput (f := attempt) TwoTerminal.fullCandidates_poly attempt_poly

theorem detect_poly : ComputableInPolyTime detect C O := by
  have found := findWithInput (test := fun (_ : CNF Nat) o => o.isSome) offers_poly
    (optionIsSome (snd C O))
  have run := optionElimWithInput (body := fun (_ : CNF Nat) o => o) found (const none) (snd C O)
  exact run.of_enc_eq (fun f => by cases h : (offers f).find? Option.isSome <;> simp [detect,h])

theorem step_poly : ComputableInPolyTime step C C := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) g => g) detect_poly id' (snd C C)
  exact run.of_enc_eq (fun f => by cases h : detect f <;> simp [step,h])

theorem run_poly : ComputableInPolyTime run C C := by
  let count := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  exact (iterate_spec count id' step_poly
    (fun (f : CNF Nat) _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl)
    (fun _ _ g _ invariant => (step_bits g).trans invariant)
    (size := fun f => (C f).length) PolyBounded.self (fun _ _ _ _ h => h)).1

theorem solve_poly : ComputableInPolyTime solve C (encOption encBool) :=
  HullSplit.solve_poly.comp run_poly

abbrev FixedThree := {f : CNF Nat // (∀ r ∈ f, r.length ≤ 3) ∧ detect f = none}

def encFixed : FixedThree ↪ List Bool := (Function.Embedding.subtype _).trans C

private def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def reduceToFixed (f : CNF Nat) : FixedThree :=
  if wide : widthCheck f then
    ⟨run f,(run_invariants f).2.2.2 ((widthCheck_iff f).mp wide),run_fixed f⟩
  else
    ⟨run [[]],(run_invariants [[]]).2.2.2 (by simp),run_fixed [[]]⟩

theorem reduceToFixed_poly : ComputableInPolyTime reduceToFixed C encFixed := by
  have test : ComputableInPolyTime widthCheck C encBool := computableInPolyTime_all_length_le 3
  apply (test.ite run_poly (const (run [[]]))).of_enc_eq
  intro f
  by_cases h : widthCheck f = true <;> simp [reduceToFixed,h,encFixed]

theorem reduceToFixed_exact (f : CNF Nat) : (reduceToFixed f).val.Satisfiable ↔ f ∈ ThreeSAT := by
  change (reduceToFixed f).val.Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases h : widthCheck f = true
  · simpa [reduceToFixed,h] using (run_invariants f).1
  · have no : ¬ (run [[]]).Satisfiable := by
      rw [(run_invariants [[]]).1]
      simp [CNF.Satisfiable,CNF.eval_cons]
    simp [reduceToFixed,h,no]

theorem P_eq_NP_of_fixed_solver (ask : FixedThree → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ f, ask f = true ↔ f.val.Satisfiable)
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding = NP encoding :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceToFixed)
    (native.comp reduceToFixed_poly) (fun f => (correct _).trans (reduceToFixed_exact f)) encoding

end CanonicalResidual.ProjectionWidth.HullRegion
