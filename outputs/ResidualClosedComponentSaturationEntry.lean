import ResidualClosedComponentSqueezeEntry
import ResidualClosedComponentSaturation

/-! Retry the actual covering residual at the fixed point of both cuts. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Repeated

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ClosedComponentSqueeze.Saturation (result result_exact result_poly)

set_option maxHeartbeats 1900000
attribute [local irreducible] BatchSaturation.decideCore ClosedComponentSqueeze.normalize result

def afterSingle (cap : Nat) (p : CNF Nat × Option Bool) : Option Bool :=
  if p.2.isSome then p.2 else ClosedComponents.finish (result cap p.1)

def retry (cap : Nat) (p : CNF Nat × Option Bool) : Option Bool :=
  if p.2.isSome then p.2 else
    let residual := ClosedComponentSqueeze.normalize cap p.1
    afterSingle cap (residual,ClosedComponents.finish residual)

def decideCore (cap : Nat) (f : CNF Nat) : Option Bool :=
  retry cap (f,BatchSaturation.decideCore f)

theorem after_single_exact {cap : Nat} {g : CNF Nat} {b : Bool}
    (reply : afterSingle cap (g,ClosedComponents.finish g) = some b) : b = true ↔ g.Satisfiable := by
  cases old : ClosedComponents.finish g with
  | none =>
    have found : ClosedComponents.finish (result cap g) = some b := by
      simpa [afterSingle,old] using reply
    exact (ClosedComponents.finish_exact found).trans (result_exact cap g).1
  | some a =>
    have eq : a = b := Option.some.inj (by simpa [afterSingle,old] using reply)
    subst b
    exact ClosedComponents.finish_exact old

theorem decide_core_exact {cap : Nat} {f : CNF Nat} {b : Bool} (reply : decideCore cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases prior : BatchSaturation.decideCore f with
  | none =>
    have found : afterSingle cap (ClosedComponentSqueeze.normalize cap f,
        ClosedComponents.finish (ClosedComponentSqueeze.normalize cap f)) = some b := by
      simpa [decideCore,retry,prior] using reply
    exact (after_single_exact found).trans (ClosedComponentSqueeze.normalize_sat cap f)
  | some a =>
    have eq : a = b := Option.some.inj (by simpa [decideCore,retry,prior] using reply)
    subst b
    exact BatchSaturation.decide_core_exact prior

theorem decide_core_retains {cap : Nat} {f : CNF Nat} {b : Bool}
    (old : ClosedComponents.decideCore cap f = some b) : decideCore cap f = some b := by
  cases prior : BatchSaturation.decideCore f with
  | none =>
    have one : ClosedComponents.finish (ClosedComponentSqueeze.normalize cap f) = some b := by
      simpa [ClosedComponents.decideCore,ClosedComponents.retry,prior] using old
    simp [decideCore,retry,afterSingle,prior,one]
  | some a =>
    have eq : a = b := Option.some.inj (by simpa [ClosedComponents.decideCore,ClosedComponents.retry,prior] using old)
    simp [decideCore,retry,prior,eq]

theorem decide_core_uses_fixed_point {cap : Nat} {f : CNF Nat}
    (prior : BatchSaturation.decideCore f = none)
    (one : ClosedComponents.finish (ClosedComponentSqueeze.normalize cap f) = none) :
    decideCore cap f = ClosedComponents.finish (result cap (ClosedComponentSqueeze.normalize cap f)) := by
  simp [decideCore,retry,afterSingle,prior,one]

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

theorem retains_attempt {cap : Nat} {q : SignQuery} {b : Bool} (old : ClosedComponents.attempt cap q = some b) :
    attempt cap q = some b := by
  by_cases checked : gate q (table q) = true
  · rw [attempt,ite_eq_left checked]
    exact decide_core_retains (by simpa only [ClosedComponents.attempt,ite_eq_left checked] using old)
  · simp only [ClosedComponents.attempt,ite_eq_right checked,reduceCtorEq] at old

theorem retains_run {cap : Nat} {q : SignQuery} {b : Bool} (old : ClosedComponents.run cap q = some b) :
    run cap q = some b := by
  cases prior : ClosedComponents.attempt cap q with
  | none =>
    have fallback : TightClosure.run q = some b :=
      by simpa [ClosedComponents.run,PureCleanup.resume,prior] using old
    cases fresh : attempt cap q with
    | none => simp [run,PureCleanup.resume,fresh,fallback]
    | some a =>
      have same := (attempt_exact fresh).trans (TightClosure.run_exact fallback).symm
      cases a <;> cases b <;> simp_all [run,PureCleanup.resume]
  | some a =>
    have same : a = b := Option.some.inj (by simpa [ClosedComponents.run,PureCleanup.resume,prior] using old)
    simp [run,PureCleanup.resume,retains_attempt prior,same]

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev O := encOption encBool
private abbrev P := encPair C O
private abbrev Q := encSignQuery
private abbrev T := encList (encPair encNat R)

attribute [local irreducible] ClosedComponents.finish in
theorem after_single_poly (cap : Nat) : ComputableInPolyTime (afterSingle cap) P O := by
  have next := ClosedComponents.finish_poly.comp ((result_poly cap).comp (fst C O))
  exact ((snd C O).optionIsSome.ite (snd C O) next).of_enc_eq (fun p => by rw [afterSingle]; rfl)

attribute [local irreducible] afterSingle ClosedComponents.finish in
theorem retry_poly (cap : Nat) : ComputableInPolyTime (retry cap) P O := by
  have residual := (ClosedComponentSqueeze.normalize_poly cap).comp (fst C O)
  have branch := ((after_single_poly cap).comp (id'.prod ClosedComponents.finish_poly)).comp residual
  exact ((snd C O).optionIsSome.ite (snd C O) branch).of_enc_eq (fun p => by rw [retry]; rfl)

attribute [local irreducible] retry in
theorem decide_core_poly (cap : Nat) : ComputableInPolyTime (decideCore cap) C O := by
  have machine := (retry_poly cap).comp (id'.prod BatchSaturation.decide_core_poly)
  exact machine.of_enc_eq (fun f => by rw [decideCore]; rfl)

theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) Q O := by
  have body := (decide_core_poly cap).comp (SharedPhases.refineRows_poly.comp (snd Q T))
  exact (gate_poly.ite body (const none)).comp (id'.prod table_poly)

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) Q O :=
  (PureCleanup.resume_poly.comp (id'.prod (attempt_poly cap))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Repeated
