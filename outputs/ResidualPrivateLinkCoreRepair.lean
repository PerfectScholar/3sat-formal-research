import ResidualImplicationWitnessRepairNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Repair

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardMiddleCut

set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ComputableInPolyTime Recovered.recover
  SharedBinaryProbeClosure.Witness.Repair.run SharedBinaryProbeClosure.Witness.run Saturation.run

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

def runRecovered (cap : Nat) (f : CNF Nat) : Option Bool :=
  (Recovered.recover cap f).bind SharedBinaryProbeClosure.Witness.Repair.run

theorem runRecovered_exact {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : runRecovered cap f = some b) : b = true ↔ f.Satisfiable := by
  cases h : Recovered.recover cap f with
  | none => simp [runRecovered,h] at hit
  | some g =>
    have yes : SharedBinaryProbeClosure.Witness.Repair.run g = some b := by
      simpa only [runRecovered,h,Option.bind_some] using hit
    exact (SharedBinaryProbeClosure.Witness.Repair.run_exact yes).trans (Recovered.recover_sound h).symm

theorem runRecovered_extends {cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Recovered.Witness.runRecovered cap f = some b) : runRecovered cap f = some b := by
  cases h : Recovered.recover cap f with
  | none => simp [Recovered.Witness.runRecovered,h] at old
  | some g =>
    have yes : SharedBinaryProbeClosure.Witness.run g = some b := by
      simpa only [Recovered.Witness.runRecovered,h,Option.bind_some] using old
    simpa only [runRecovered,h,Option.bind_some] using SharedBinaryProbeClosure.Witness.Repair.run_extends yes

theorem runRecovered_sourceImage (f : CNF Nat) :
    runRecovered 0 (sourceImage f) = SharedBinaryProbeClosure.Witness.Repair.run (Barrier.source f) := by
  simp only [runRecovered,Recovered.recover_sourceImage,Option.bind_some]

def run (f : CNF Nat) : Option Bool := (runRecovered 0 f).orElse (fun _ => Saturation.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases trial : runRecovered 0 f with
  | none => exact Saturation.run_exact (by simpa [run,trial] using hit)
  | some a =>
    have eq : a = b := by simpa [run,trial] using hit
    exact runRecovered_exact (trial.trans (congrArg some eq))

theorem run_extends {f : CNF Nat} {b : Bool} (old : Recovered.Witness.run f = some b) : run f = some b := by
  cases trial : runRecovered 0 f with
  | some a =>
    have new : run f = some a := by simp [run,trial]
    have agrees : (a = true) ↔ (b = true) := (run_exact new).trans (Recovered.Witness.run_exact old).symm
    have same : a = b := Bool.eq_iff_iff.mpr agrees
    exact new.trans (congrArg some same)
  | none =>
    have earlier : Recovered.Witness.runRecovered 0 f = none := by
      cases h : Recovered.Witness.runRecovered 0 f with
      | none => rfl
      | some a =>
        have answer := runRecovered_extends h
        rw [trial] at answer
        contradiction
    simpa [Recovered.Witness.run,earlier,run,trial] using old

theorem runRecovered_poly (cap : Nat) : ComputableInPolyTime (runRecovered cap) C O := by
  let result := optionElimWithInput (body := fun (_ : CNF Nat) g => SharedBinaryProbeClosure.Witness.Repair.run g)
    (Recovered.recover_poly cap) (const (none : Option Bool))
    (SharedBinaryProbeClosure.Witness.Repair.run_poly.comp (snd C C))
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

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Repair
