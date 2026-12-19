import ResidualClosedComponentSaturationEntry
import ResidualPositiveWitnessProjection

/-! Retry an unresolved covering fixed point by eliminating its selected witness names. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ClosedComponentSqueeze.Saturation (result result_exact result_poly)
open TwoTerminal.SignedIncidence.PositiveWitness (project_sat project_poly)

set_option maxHeartbeats 1550000
attribute [local irreducible] BatchSaturation.decideCore ClosedComponentSqueeze.normalize result finish

private abbrev C := encCNF
private abbrev O := encOption encBool
private abbrev P := encPair C O
private abbrev Q := encSignQuery
private abbrev T := encList (encPair encNat BatchBinary.encRow)

private def resume (next : CNF Nat → Option Bool) (p : CNF Nat × Option Bool) : Option Bool :=
  if p.2.isSome then p.2 else next p.1

private theorem resume_exact {g : CNF Nat} {old : Option Bool} {next : CNF Nat → Option Bool} {b : Bool}
    (oldExact : ∀ c,old = some c → (c = true ↔ g.Satisfiable))
    (nextExact : next g = some b → (b = true ↔ g.Satisfiable))
    (reply : resume next (g,old) = some b) : b = true ↔ g.Satisfiable := by
  cases found : old with
  | none => exact nextExact (by simpa [resume,found] using reply)
  | some a => exact oldExact b (by simpa [resume,found] using reply)

private theorem resume_poly {next : CNF Nat → Option Bool} (native : ComputableInPolyTime next C O) :
    ComputableInPolyTime (resume next) P O :=
  ((snd C O).optionIsSome.ite (snd C O) (native.comp (fst C O))).of_enc_eq (fun _ => rfl)

def projected (g : CNF Nat) : CNF Nat :=
  TwoTerminal.SignedIncidence.PositiveWitness.project (PureSweep.prepare g.dedup)

theorem projected_exact (g : CNF Nat) : (projected g).Satisfiable ↔ g.Satisfiable :=
  (project_sat _).trans ((PureSweep.prepare_sat _).trans
    (exists_congr (fun _ => by rw [WidthThreeProjection.dedup_eval])))

theorem projected_poly : ComputableInPolyTime projected C C :=
  (project_poly.comp (PureSweep.prepare_poly.comp (AutarkyProfile.dedup_poly BatchBinary.encRow))).of_enc_eq
    (fun _ => rfl)

def finishFixed (g : CNF Nat) : Option Bool := resume (finish ∘ projected) (g,finish g)

theorem finish_fixed_exact {g : CNF Nat} {b : Bool} (reply : finishFixed g = some b) :
    b = true ↔ g.Satisfiable :=
  resume_exact (next := finish ∘ projected) (fun _ h => finish_exact h) (fun found =>
    (finish_exact found).trans (projected_exact g)) reply

theorem finish_fixed_retains {g : CNF Nat} {b : Bool} (old : finish g = some b) :
    finishFixed g = some b := by simp [finishFixed,resume,old]

theorem finish_fixed_fallback {g : CNF Nat} (old : finish g = none) :
    finishFixed g = finish (projected g) := by simp [finishFixed,resume,old]

attribute [local irreducible] projected in
theorem finish_fixed_poly : ComputableInPolyTime finishFixed C O :=
  ((resume_poly (finish_poly.comp projected_poly)).comp (id'.prod finish_poly)).of_enc_eq (fun _ => rfl)

def afterSingle (cap : Nat) (p : CNF Nat × Option Bool) : Option Bool :=
  resume (finishFixed ∘ result cap) p

def retry (cap : Nat) (p : CNF Nat × Option Bool) : Option Bool :=
  resume (fun g => let h := ClosedComponentSqueeze.normalize cap g; afterSingle cap (h,finish h)) p

def decideCore (cap : Nat) (f : CNF Nat) : Option Bool := retry cap (f,BatchSaturation.decideCore f)

private theorem after_single_exact {cap : Nat} {f : CNF Nat} {b : Bool}
    (reply : afterSingle cap (f,finish f) = some b) : b = true ↔ f.Satisfiable :=
  resume_exact (next := finishFixed ∘ result cap) (fun _ h => finish_exact h) (fun h =>
    (finish_fixed_exact h).trans (result_exact cap f).1) reply

theorem decide_core_exact {cap : Nat} {f : CNF Nat} {b : Bool} (reply : decideCore cap f = some b) :
    b = true ↔ f.Satisfiable :=
  resume_exact (next := fun g => let h := ClosedComponentSqueeze.normalize cap g; afterSingle cap (h,finish h))
    (fun _ h => BatchSaturation.decide_core_exact h) (fun h =>
      (after_single_exact h).trans (ClosedComponentSqueeze.normalize_sat cap f)) reply

theorem decide_core_retains {cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Repeated.decideCore cap f = some b) : decideCore cap f = some b := by
  cases before : BatchSaturation.decideCore f with
  | some a => simpa [decideCore,retry,resume,before,Repeated.decideCore,Repeated.retry] using old
  | none =>
    cases single : finish (ClosedComponentSqueeze.normalize cap f) with
    | some a =>
      simpa [decideCore,retry,afterSingle,resume,before,single,Repeated.decideCore,Repeated.retry,
        Repeated.afterSingle] using old
    | none =>
      have done : finish (result cap (ClosedComponentSqueeze.normalize cap f)) = some b :=
        by simpa [Repeated.decideCore,Repeated.retry,Repeated.afterSingle,before,single] using old
      simpa [decideCore,retry,afterSingle,resume,before,single] using finish_fixed_retains done

theorem decide_core_projects_fixed {cap : Nat} {f : CNF Nat}
    (early : BatchSaturation.decideCore f = none)
    (once : finish (ClosedComponentSqueeze.normalize cap f) = none)
    (fixed : finish (result cap (ClosedComponentSqueeze.normalize cap f)) = none) :
    decideCore cap f = finish (projected (result cap (ClosedComponentSqueeze.normalize cap f))) := by
  simpa [decideCore,retry,afterSingle,resume,early,once] using finish_fixed_fallback fixed

theorem unresolved_reaches_projection {cap : Nat} {f : CNF Nat} (reply : decideCore cap f = none) :
    finish (projected (result cap (ClosedComponentSqueeze.normalize cap f))) = none := by
  cases early : BatchSaturation.decideCore f with
  | some value => simp [decideCore,retry,resume,early] at reply
  | none =>
    cases once : finish (ClosedComponentSqueeze.normalize cap f) with
    | some value => simp [decideCore,retry,resume,afterSingle,early,once] at reply
    | none =>
      cases final : finish (result cap (ClosedComponentSqueeze.normalize cap f)) with
      | none => exact (decide_core_projects_fixed early once final).symm.trans reply
      | some value =>
        have settled := finish_fixed_retains final
        simp [decideCore,retry,resume,afterSingle,early,once,settled,Function.comp_apply] at reply

attribute [local irreducible] finishFixed afterSingle retry

private theorem after_single_poly (cap : Nat) : ComputableInPolyTime (afterSingle cap) P O :=
  (resume_poly (finish_fixed_poly.comp (result_poly cap))).of_enc_eq (fun p => by rw [afterSingle])

private theorem retry_poly (cap : Nat) : ComputableInPolyTime (retry cap) P O :=
  (resume_poly (((after_single_poly cap).comp (id'.prod finish_poly)).comp
    (ClosedComponentSqueeze.normalize_poly cap))).of_enc_eq (fun p => by rw [retry]; rfl)

theorem decide_core_poly (cap : Nat) : ComputableInPolyTime (decideCore cap) C O :=
  ((retry_poly cap).comp (id'.prod BatchSaturation.decide_core_poly)).of_enc_eq (fun f => by rw [decideCore]; rfl)

def attempt (cap : Nat) (q : SignQuery) : Option Bool :=
  let rows := table q
  if gate q rows then decideCore cap (SharedPhases.refineRows rows) else none

def run (cap : Nat) (q : SignQuery) : Option Bool := PureCleanup.resume (q,attempt cap q)

attribute [local irreducible] decideCore SharedPhases.refineRows

theorem attempt_exact {cap : Nat} {q : SignQuery} {b : Bool} (reply : attempt cap q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  by_cases checked : gate q (table q) = true
  · exact (decide_core_exact (by simpa only [attempt,ite_eq_left checked] using reply)).trans
      (SharedPhases.refined_exact checked)
  · simp only [attempt,ite_eq_right checked,reduceCtorEq] at reply

theorem run_exact {cap : Nat} {q : SignQuery} {b : Bool} (reply : run cap q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  by_cases got : (attempt cap q).isSome = true
  · exact attempt_exact (by simpa only [run,PureCleanup.resume,ite_eq_left got] using reply)
  · exact TightClosure.run_exact (by simpa only [run,PureCleanup.resume,ite_eq_right got] using reply)

theorem retains_attempt {cap : Nat} {q : SignQuery} {b : Bool} (old : Repeated.attempt cap q = some b) :
    attempt cap q = some b := by
  by_cases checked : gate q (table q) = true
  · rw [attempt,ite_eq_left checked]
    exact decide_core_retains (by simpa only [Repeated.attempt,ite_eq_left checked] using old)
  · simp only [Repeated.attempt,ite_eq_right checked,reduceCtorEq] at old

theorem retains_run {cap : Nat} {q : SignQuery} {b : Bool} (old : Repeated.run cap q = some b) :
    run cap q = some b := by
  cases prior : Repeated.attempt cap q with
  | none =>
    have fallback : TightClosure.run q = some b := by simpa [Repeated.run,PureCleanup.resume,prior] using old
    cases answer : attempt cap q with
    | none => simp [run,PureCleanup.resume,answer,fallback]
    | some a =>
      have same := (attempt_exact answer).trans (TightClosure.run_exact fallback).symm
      cases a <;> cases b <;> simp_all [run,PureCleanup.resume]
  | some a =>
    have same : a = b := Option.some.inj (by simpa [Repeated.run,PureCleanup.resume,prior] using old)
    simp [run,PureCleanup.resume,retains_attempt prior,same]

theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) Q O := by
  have body := (decide_core_poly cap).comp (SharedPhases.refineRows_poly.comp (snd Q T))
  exact (gate_poly.ite body (const none)).comp (id'.prod table_poly)

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) Q O :=
  (PureCleanup.resume_poly.comp (id'.prod (attempt_poly cap))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses
