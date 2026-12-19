import ResidualSignedIncidenceCountNative
import ResidualAffineSignalExteriorSupportCliqueCorePolarNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.SignedCount

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.TwoTerminal

set_option maxRecDepth 8000
set_option maxHeartbeats 5600000

def binary (f : CNF Nat) : Option Bool := if fits f then some (TwoSAT.solve f) else none

def reduced (f : CNF Nat) : Option Bool :=
  (binary f).orElse fun _ => binary (SignedIncidence.ComponentCount.stabilize f)

def run (q : Source) : Option Bool := (PolarQuotient.compile q).bind reduced

def solve (cap : Nat) (q : Source) : Option Bool := (run q).orElse fun _ => Core.solve cap q

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := (Entry.recognize f).bind (solve cap)

theorem binary_exact {f : CNF Nat} {b : Bool} (answer : binary f = some b) : b = true ↔ f.Satisfiable := by
  unfold binary at answer
  split at answer
  · rename_i thin
    have short : ∀ r ∈ f,r.length ≤ 2 := fun r used => of_decide_eq_true (List.all_eq_true.mp thin r used)
    cases Option.some.inj answer
    exact (TwoSAT.solve_eq_true_iff f).trans (and_iff_right short)
  · contradiction

theorem reduced_exact {f : CNF Nat} {b : Bool} (answer : reduced f = some b) : b = true ↔ f.Satisfiable := by
  cases core : binary f with
  | none => exact (binary_exact (by simpa [reduced,core] using answer)).trans (SignedIncidence.ComponentCount.stabilize_sat f)
  | some c =>
    have eq : c = b := Option.some.inj (by simpa [reduced,core] using answer)
    exact eq ▸ binary_exact core

theorem run_exact {q : Source} {b : Bool} (answer : run q = some b) : b = true ↔ realizes q := by
  obtain ⟨f,ready,result⟩ := Option.bind_eq_some_iff.mp answer
  exact (reduced_exact result).trans (PolarQuotient.compile_sat ready)

theorem solve_exact {cap : Nat} {q : Source} {b : Bool} (answer : solve cap q = some b) : b = true ↔ realizes q := by
  cases core : run q with
  | none => exact Core.solve_exact (by simpa [solve,core] using answer)
  | some c =>
    have eq : c = b := Option.some.inj (by simpa [solve,core] using answer)
    exact eq ▸ run_exact core

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨q,ready,result⟩ := Option.bind_eq_some_iff.mp answer
  exact (solve_exact result).trans (exists_congr (fun a => (Entry.recognize_exact ready a).symm))

theorem run_retains {q : Source} {b : Bool} (prior : PolarQuotient.solve q = some b) : run q = some b := by
  obtain ⟨f,ready,result⟩ := Option.bind_eq_some_iff.mp prior
  have base : binary f = some b := result
  have solved : reduced f = some b := by simp [reduced,base]
  exact Option.bind_eq_some_iff.mpr ⟨f,ready,solved⟩

theorem solve_retains_core {cap : Nat} {q : Source} {b : Bool} (prior : Core.solve cap q = some b) : solve cap q = some b := by
  cases core : run q with
  | none => simp [solve,core,prior]
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((run_exact core).trans (Core.solve_exact prior).symm)
    simp [solve,core,eq]

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (prior : PolarQuotient.solveCNF cap f = some b) :
    solveCNF cap f = some b := by
  cases picked : Entry.recognize f with
  | none => simp [PolarQuotient.solveCNF,PolarQuotient.run,Core.solveCNF,picked] at prior
  | some q =>
    rw [solveCNF,picked,Option.bind_some]
    cases old : PolarQuotient.solve q with
    | some c =>
      have eq : c = b := by simpa [PolarQuotient.solveCNF,PolarQuotient.run,picked,old] using prior
      simp [solve,run_retains old,eq]
    | none =>
      have ancillary : Core.solve cap q = some b := by
        simpa [PolarQuotient.solveCNF,PolarQuotient.run,Core.solveCNF,picked,old] using prior
      exact solve_retains_core ancillary

private abbrev C := encCNF
private abbrev S := encPair C (encList (encList encNat))
private abbrev O := encOption encBool

theorem binary_poly : ComputableInPolyTime binary C O :=
  ExteriorPeel.fits_poly.ite ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) (const none)

theorem reduced_poly : ComputableInPolyTime reduced C O :=
  BinaryTorsoPath.Mixed.orElse_poly binary_poly (binary_poly.comp SignedIncidence.ComponentCount.stabilize_poly)

theorem run_poly : ComputableInPolyTime run S O :=
  (optionElimWithInput (body := fun (_ : Source) f => reduced f) PolarQuotient.compile_poly (const none)
    (reduced_poly.comp (snd S C))).of_enc_eq (fun q => by cases ready : PolarQuotient.compile q <;> simp [run,ready])

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly run_poly (Core.solve_poly cap)

theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) q => solve cap q) Entry.recognize_poly (const none)
    ((solve_poly cap).comp (snd C S))).of_enc_eq (fun f => by cases selected : Entry.recognize f <;> simp [solveCNF,selected])

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.SignedCount
