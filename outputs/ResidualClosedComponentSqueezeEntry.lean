import ResidualClosedComponentSqueeze
import ResidualSignedChoiceHallCoverageAnchorBinarySaturationNative

/-! Share the prepared covering core between the original and the component-aware route. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
attribute [local irreducible] BatchSaturation.decideCore ClosedComponentSqueeze.normalize

def finish (g : CNF Nat) : Option Bool :=
  if Probe.emptyRow g then some false else BatchSaturation.decideCore g

theorem finish_exact {g : CNF Nat} {b : Bool} (reply : finish g = some b) :
    b = true ↔ g.Satisfiable := by
  by_cases absent : Probe.emptyRow g = true
  · have same : b = false := Option.some.inj (by simpa only [finish,ite_eq_left absent] using reply.symm)
    have void := (Probe.emptyRow_iff _).mp absent
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,model⟩
    have nil := (CNF.eval_eq_true_iff ..).mp model [] void
    simp [Clause.eval_nil] at nil
  · exact BatchSaturation.decide_core_exact (by simpa only [finish,ite_eq_right absent] using reply)

def retry (cap : Nat) (p : CNF Nat × Option Bool) : Option Bool :=
  if p.2.isSome then p.2 else finish (ClosedComponentSqueeze.normalize cap p.1)

def decideCore (cap : Nat) (f : CNF Nat) : Option Bool :=
  retry cap (f,BatchSaturation.decideCore f)

theorem decide_core_exact {cap : Nat} {f : CNF Nat} {b : Bool} (reply : decideCore cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : BatchSaturation.decideCore f with
  | none =>
    have found : finish (ClosedComponentSqueeze.normalize cap f) = some b := by
      simpa [decideCore,retry,old] using reply
    exact (finish_exact found).trans (ClosedComponentSqueeze.normalize_sat cap f)
  | some a =>
    have same : a = b := Option.some.inj (by simpa [decideCore,retry,old] using reply)
    subst b
    exact BatchSaturation.decide_core_exact old

theorem decide_core_retains (cap : Nat) {f : CNF Nat} {b : Bool}
    (prior : BatchSaturation.decideCore f = some b) : decideCore cap f = some b := by
  simp [decideCore,retry,prior]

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

theorem retains_attempt (cap : Nat) {q : SignQuery} {b : Bool} (old : BatchSaturation.attempt q = some b) :
    attempt cap q = some b := by
  by_cases checked : gate q (table q) = true
  · rw [attempt,ite_eq_left checked]
    exact decide_core_retains cap (by simpa only [BatchSaturation.attempt,ite_eq_left checked] using old)
  · simp only [BatchSaturation.attempt,ite_eq_right checked,reduceCtorEq] at old

theorem retains_run (cap : Nat) {q : SignQuery} {b : Bool} (old : BatchSaturation.run q = some b) :
    run cap q = some b := by
  cases prior : BatchSaturation.attempt q with
  | none =>
    have fallback : TightClosure.run q = some b :=
      by simpa [BatchSaturation.run,PureCleanup.resume,prior] using old
    cases fresh : attempt cap q with
    | none => simp [run,PureCleanup.resume,fresh,fallback]
    | some a =>
      have same := (attempt_exact fresh).trans (TightClosure.run_exact fallback).symm
      cases a <;> cases b <;> simp_all [run,PureCleanup.resume]
  | some a =>
    have same : a = b := Option.some.inj (by simpa [BatchSaturation.run,PureCleanup.resume,prior] using old)
    simp [run,PureCleanup.resume,retains_attempt cap prior,same]

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev O := encOption encBool
private abbrev P := encPair C O
private abbrev Q := encSignQuery
private abbrev T := encList (encPair encNat R)

theorem finish_poly : ComputableInPolyTime finish C O :=
  Probe.emptyRow_poly.ite (const (some false)) BatchSaturation.decide_core_poly

attribute [local irreducible] finish in
theorem retry_poly (cap : Nat) : ComputableInPolyTime (retry cap) P O := by
  have normalized := ClosedComponentSqueeze.normalize_poly cap
  have machine := (snd C O).optionIsSome.ite (snd C O) ((finish_poly.comp normalized).comp (fst C O))
  exact machine.of_enc_eq (fun x => by rw [retry]; rfl)

attribute [local irreducible] retry in
theorem decide_core_poly (cap : Nat) : ComputableInPolyTime (decideCore cap) C O := by
  have machine := (retry_poly cap).comp (id'.prod BatchSaturation.decide_core_poly)
  exact machine.of_enc_eq (fun f => by rw [decideCore]; rfl)

theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) Q O := by
  have body := (decide_core_poly cap).comp (SharedPhases.refineRows_poly.comp (snd Q T))
  exact (gate_poly.ite body (const none)).comp (id'.prod table_poly)

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) Q O :=
  (PureCleanup.resume_poly.comp (id'.prod (attempt_poly cap))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents
