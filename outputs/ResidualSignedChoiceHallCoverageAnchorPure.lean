import ResidualSignedChoiceHallCoverageAnchorBarrier
import ResidualPureSweepNative

/-! Eliminate pure literals after the anchor quotient, before applying the width test. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.PureCleanup

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def reduce (rows : RecordTable) : CNF Nat := PureSweep.prepare (prepared rows)

def attempt (q : SignQuery) : Option Bool :=
  let rows := table q
  if gate q rows then decidePrepared (reduce rows) else none

def resume (p : SignQuery × Option Bool) : Option Bool :=
  if p.2.isSome then p.2 else TightClosure.run p.1

def run (q : SignQuery) : Option Bool := resume (q,attempt q)

theorem reduce_exact {q : SignQuery} (checked : gate q (table q) = true) :
    (reduce (table q)).Satisfiable ↔ Feasible q.2.1.toFinset (PairSaturation.options q) :=
  (PureSweep.prepare_sat _).trans (prepared_exact checked)

theorem reduce_sublist (rows : RecordTable) : (reduce rows).Sublist (prepared rows) :=
  PureSweep.prepare_sublist _

theorem reduce_both (rows : RecordTable) : PureSweep.BothSigns (reduce rows) :=
  PureSweep.prepare_both _

theorem attempt_exact {q : SignQuery} {b : Bool} (out : attempt q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  by_cases checked : gate q (table q) = true
  · exact (decidePrepared_exact (by simpa only [attempt,ite_eq_left checked] using out)).trans
      (reduce_exact checked)
  · simp only [attempt,ite_eq_right checked,reduceCtorEq] at out

theorem run_exact {q : SignQuery} {b : Bool} (out : run q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  by_cases got : (attempt q).isSome = true
  · exact attempt_exact (by simpa only [run,resume,ite_eq_left got] using out)
  · exact TightClosure.run_exact (by simpa only [run,resume,ite_eq_right got] using out)

theorem answers_on_width {q : SignQuery} (checked : gate q (table q) = true)
    (width : ∀ c ∈ reduce (table q),c.length ≤ 2) :
    attempt q = some (TwoSAT.solve (reduce (table q))) := by
  have fits : (reduce (table q)).all (fun c => decide (c.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun c h => decide_eq_true (width c h))
  rw [attempt,ite_eq_left checked,decidePrepared,ite_eq_left fits]

theorem answers_if_wide_pure {q : SignQuery} (checked : gate q (table q) = true)
    (pure : ∀ r ∈ prepared (table q), 2 < r.length →
      ∃ l ∈ r, PureSweep.occurs (prepared (table q)) (l.1,!l.2) = false) :
    attempt q = some (TwoSAT.solve (reduce (table q))) := by
  apply answers_on_width checked
  intro r used
  by_contra wide
  obtain ⟨l,hit,alone⟩ := pure r ((reduce_sublist _).subset used) (Nat.lt_of_not_ge wide)
  have live := CNF.mem_vars.mpr ⟨r,used,l.2,hit⟩
  obtain ⟨s,kept,opposite⟩ := reduce_both (table q) l.1 live (!l.2)
  have contradiction := (PureSweep.occurs_iff _ _).mpr ⟨s,(reduce_sublist _).subset kept,opposite⟩
  rw [alone] at contradiction
  cases contradiction

theorem retains_attempt {q : SignQuery} {b : Bool} (prior : CoverageAnchors.attempt q = some b) :
    attempt q = some b := by
  have checked : gate q (table q) = true := by
    by_contra missed
    simp only [CoverageAnchors.attempt,ite_eq_right missed,reduceCtorEq] at prior
  have width : (prepared (table q)).all (fun c => decide (c.length ≤ 2)) = true := by
    by_contra missed
    simp only [CoverageAnchors.attempt,ite_eq_left checked,decidePrepared,ite_eq_right missed,reduceCtorEq] at prior
  have answer := answers_on_width checked (fun c h =>
    of_decide_eq_true (List.all_eq_true.mp width c ((reduce_sublist _).subset h)))
  have same := (attempt_exact answer).trans (CoverageAnchors.attempt_exact prior).symm
  cases b <;> cases fresh : TwoSAT.solve (reduce (table q)) <;> simp_all

theorem retains_run {q : SignQuery} {b : Bool} (prior : CoverageAnchors.run q = some b) :
    run q = some b := by
  cases old : CoverageAnchors.attempt q with
  | none =>
    have fallback : TightClosure.run q = some b := by simpa [CoverageAnchors.run,old] using prior
    cases new : attempt q with
    | none => simp [run,resume,new,fallback]
    | some c =>
      have same := (attempt_exact new).trans (TightClosure.run_exact fallback).symm
      cases c <;> cases b <;> simp_all [run,resume]
  | some c =>
    have eq : c = b := Option.some.inj (by simpa [CoverageAnchors.run,old] using prior)
    simp [run,resume,retains_attempt old,eq]

private abbrev Q := encSignQuery
private abbrev O := encOption encBool
private abbrev T := encList (encPair encNat BatchBinary.encRow)
private abbrev C := encCNF

theorem reduce_poly : ComputableInPolyTime reduce T C :=
  (PureSweep.prepare_poly.comp prepared_poly).of_enc_eq (fun _ => rfl)

attribute [local irreducible] reduce

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  have body := decidePrepared_poly.comp (reduce_poly.comp (snd Q T))
  exact (gate_poly.ite body (const none)).comp (id'.prod table_poly)

theorem resume_poly : ComputableInPolyTime resume (encPair Q O) O :=
  ((snd Q O).optionIsSome.ite (snd Q O) (TightClosure.run_poly.comp (fst Q O))).of_enc_eq (fun _ => rfl)

theorem run_poly : ComputableInPolyTime run Q O :=
  (resume_poly.comp (id'.prod attempt_poly)).of_enc_eq (fun _ => rfl)

def small (agree : Bool) : SignQuery :=
  (List.range 6,List.range 6,
    [(if agree then [0] else [0,5],if agree then [0,3,4,5] else [0,3,4]),
      ([1],[1,3]),([2],[2,3])])

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2500000 in
theorem small_comparison :
    CoverageAnchors.attempt (small true) = none ∧ CoverageAnchors.attempt (small false) = none ∧
    attempt (small true) = some true ∧ attempt (small false) = some false := by
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.PureCleanup
