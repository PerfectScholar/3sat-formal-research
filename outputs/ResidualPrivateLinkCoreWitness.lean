import ResidualSharedBinaryProbeWitness
import ResidualPrivateLinkCoreRecoveryNative
import ResidualHornPairNative

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 880000
set_option maxRecDepth 4800
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encPair C C
private abbrev Trial := encPair P R
private abbrev Preference := encPair C N

theorem clean_poly : ComputableInPolyTime clean C C :=
  filter (bool_not.comp HornPair.tautology_poly)

private theorem prefer_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => prefer p.1 p.2) Preference B := by
  let name := (fst Preference R).snd'
  let literal := name.prod (const (encOut := B) true)
  exact anyWithInput (test := fun (p : CNF Nat × Nat) r => r.contains (p.2,true))
    (fst C N) (contains (snd Preference R) literal)

attribute [local irreducible] prefer TwoSAT.assignment in
theorem completion_poly : ComputableInPolyTime
    (fun p : (CNF Nat × CNF Nat) × Nat => completion p.1.1 p.1.2 p.2) (encPair P N) B := by
  let f := (fst P N).fst'
  let p := (fst P N).snd'
  let v := snd P N
  let active := contains ((CNF.computableInPolyTime_distinctVars N).comp p) v
  exact active.ite (TwoSAT.computableInPolyTime_assignment.comp (p.prod v))
    (prefer_poly.comp (f.prod v))

attribute [local irreducible] completion TwoSAT.solve in
theorem check_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => check p.1 p.2) P B :=
  bool_and' (TwoSAT.computableInPolyTime_solve.comp (snd C C))
    (CNF.computableInPolyTime_eval (fst C C) completion_poly)

attribute [local irreducible] prepared clean check in
theorem probe_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat =>
    probe p.1.1 p.1.2 p.2) Trial B :=
  check_poly.comp ((fst P R).fst'.prod (clean_poly.comp prepared_poly))

attribute [local irreducible] probe TwoSAT.solve pool in
theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => finish p.1 p.2) P O := by
  let tested := anyWithInput (test := fun (p : CNF Nat × CNF Nat) r => probe p.1 p.2 r)
    (pool_poly.comp (fst C C)) probe_poly
  let invalid := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (snd C C))
  exact ite' invalid (const (some false)) (ite' tested (const (some true)) (const none))

attribute [local irreducible] close probe finish in
theorem run_poly : ComputableInPolyTime run C O := by
  let early := probe_poly.comp ((id'.prod (const ([] : CNF Nat))).prod (const ([] : Clause Nat)))
  exact ite' early (const (some true)) (finish_poly.comp (id'.prod close_poly))

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Witness

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardMiddleCut

set_option maxHeartbeats 1040000
set_option maxRecDepth 4900

attribute [local irreducible] ComputableInPolyTime Recovered.recover
  SharedBinaryProbeClosure.Witness.run SharedBinaryProbeClosure.run Saturation.run

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

def runRecovered (cap : Nat) (f : CNF Nat) : Option Bool :=
  (Recovered.recover cap f).bind SharedBinaryProbeClosure.Witness.run

theorem runRecovered_exact {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : runRecovered cap f = some b) : b = true ↔ f.Satisfiable := by
  cases h : Recovered.recover cap f with
  | none => simp [runRecovered,h] at hit
  | some g =>
    have yes : SharedBinaryProbeClosure.Witness.run g = some b := by
      simpa only [runRecovered,h,Option.bind_some] using hit
    exact (SharedBinaryProbeClosure.Witness.run_exact yes).trans (Recovered.recover_sound h).symm

theorem runRecovered_extends {cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Recovered.runRecovered cap f = some b) : runRecovered cap f = some b := by
  cases h : Recovered.recover cap f with
  | none => simp [Recovered.runRecovered,h] at old
  | some g =>
    have yes : SharedBinaryProbeClosure.run g = some b := by
      simpa only [Recovered.runRecovered,h,Option.bind_some] using old
    simpa only [runRecovered,h,Option.bind_some] using SharedBinaryProbeClosure.Witness.run_extends yes

theorem runRecovered_sourceImage (f : CNF Nat) :
    runRecovered 0 (sourceImage f) = SharedBinaryProbeClosure.Witness.run (Barrier.source f) := by
  simp only [runRecovered,Recovered.recover_sourceImage,Option.bind_some]

def run (f : CNF Nat) : Option Bool := (runRecovered 0 f).orElse (fun _ => Saturation.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases trial : runRecovered 0 f with
  | none => exact Saturation.run_exact (by simpa [run,trial] using hit)
  | some a =>
    have eq : a = b := by simpa [run,trial] using hit
    exact runRecovered_exact (trial.trans (congrArg some eq))

theorem run_extends {f : CNF Nat} {b : Bool} (old : Recovered.run f = some b) : run f = some b := by
  cases trial : runRecovered 0 f with
  | some a =>
    have new : run f = some a := by simp [run,trial]
    have agrees : (a = true) ↔ (b = true) := (run_exact new).trans (Recovered.run_exact old).symm
    have same : a = b := Bool.eq_iff_iff.mpr agrees
    exact new.trans (congrArg some same)
  | none =>
    have earlier : Recovered.runRecovered 0 f = none := by
      cases h : Recovered.runRecovered 0 f with
      | none => rfl
      | some a =>
        have answer := runRecovered_extends h
        rw [trial] at answer
        contradiction
    simpa [Recovered.run,earlier,run,trial] using old

theorem runRecovered_poly (cap : Nat) : ComputableInPolyTime (runRecovered cap) C O := by
  let result := optionElimWithInput (body := fun (_ : CNF Nat) g => SharedBinaryProbeClosure.Witness.run g)
    (Recovered.recover_poly cap) (const (none : Option Bool)) (SharedBinaryProbeClosure.Witness.run_poly.comp (snd C C))
  exact result.of_enc_eq (fun f => by cases h : Recovered.recover cap f <;> simp [runRecovered,h])

attribute [local irreducible] runRecovered in
theorem run_poly : ComputableInPolyTime run C O := by
  let result := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (runRecovered_poly 0) Saturation.run_poly ((optionSome B).comp (snd C B))
  exact result.of_enc_eq (fun f => by cases h : runRecovered 0 f <;> simp [run,h])

attribute [local irreducible] run sourceImage in
theorem P_eq_NP_of_image_coverage
    (covered : ∀ f : CNF Nat, ∃ b, run (sourceImage f) = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let verdict (f : CNF Nat) := (run (sourceImage f)).getD false
  have native : ComputableInPolyTime verdict C B := optionGetDWithInput (run_poly.comp source_poly) (const false)
  have inP : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨verdict,native,?_⟩
    intro f
    obtain ⟨b,answer⟩ := covered f
    simpa only [verdict,answer,Option.getD_some] using ((run_exact answer).trans (source_correct f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Witness
