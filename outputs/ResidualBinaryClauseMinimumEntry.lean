import ResidualBinaryClauseMinimumNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.BinaryMinimum

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryClauseMinimum (close_sat)
open CanonicalResidual.TwoTerminal
open SignedCount (binary binary_exact binary_poly)

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def finish (f : CNF Nat) : Option Bool :=
  (binary f).orElse fun _ => binary (CanonicalResidual.BinaryClauseMinimum.close f)

def reduced (f : CNF Nat) : Option Bool :=
  (binary f).orElse fun _ => finish (SignedIncidence.ComponentCount.stabilize f)

def run (q : Source) : Option Bool := (PolarQuotient.compile q).bind reduced

def solve (cap : Nat) (q : Source) : Option Bool := (run q).orElse fun _ => Core.solve cap q

def fromSource (cap : Nat) (f : CNF Nat) : Option Bool := (Entry.recognize f).bind (solve cap)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := (finish f).orElse fun _ => fromSource cap f

theorem finish_exact {f : CNF Nat} {b : Bool} (answer : finish f = some b) : b = true ↔ f.Satisfiable := by
  cases initial : binary f with
  | none => exact (binary_exact (by simpa [finish,initial] using answer)).trans (close_sat f)
  | some c =>
    have eq : c = b := by simpa [finish,initial] using answer
    exact eq ▸ binary_exact initial

theorem reduced_exact {f : CNF Nat} {b : Bool} (answer : reduced f = some b) : b = true ↔ f.Satisfiable := by
  cases initial : binary f with
  | none =>
    have result : finish (SignedIncidence.ComponentCount.stabilize f) = some b := by
      simpa [reduced,initial] using answer
    exact (finish_exact result).trans (SignedIncidence.ComponentCount.stabilize_sat f)
  | some c =>
    have eq : c = b := by simpa [reduced,initial] using answer
    exact eq ▸ binary_exact initial

theorem run_exact {q : Source} {b : Bool} (answer : run q = some b) : b = true ↔ realizes q := by
  obtain ⟨f,ready,result⟩ := Option.bind_eq_some_iff.mp answer
  exact (reduced_exact result).trans (PolarQuotient.compile_sat ready)

theorem solve_exact {cap : Nat} {q : Source} {b : Bool} (answer : solve cap q = some b) : b = true ↔ realizes q := by
  cases initial : run q with
  | none => exact Core.solve_exact (by simpa [solve,initial] using answer)
  | some c =>
    have eq : c = b := by simpa [solve,initial] using answer
    exact eq ▸ run_exact initial

private theorem fromSource_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : fromSource cap f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨q,ready,result⟩ := Option.bind_eq_some_iff.mp answer
  exact (solve_exact result).trans (exists_congr (fun a => (Entry.recognize_exact ready a).symm))

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  cases initial : finish f with
  | none => exact fromSource_exact (by simpa [solveCNF,initial] using answer)
  | some c =>
    have eq : c = b := by simpa [solveCNF,initial] using answer
    exact eq ▸ finish_exact initial

private theorem reduced_retains {f : CNF Nat} {b : Bool} (prior : SignedCount.reduced f = some b) : reduced f = some b := by
  cases initial : binary f with
  | none =>
    have counted : binary (SignedIncidence.ComponentCount.stabilize f) = some b := by
      simpa [SignedCount.reduced,initial] using prior
    simp [reduced,initial,finish,counted]
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((binary_exact initial).trans (SignedCount.reduced_exact prior).symm)
    rw [reduced,initial]
    exact congrArg some eq

private theorem run_retains {q : Source} {b : Bool} (prior : SignedCount.run q = some b) : run q = some b := by
  obtain ⟨f,ready,result⟩ := Option.bind_eq_some_iff.mp prior
  exact Option.bind_eq_some_iff.mpr ⟨f,ready,reduced_retains result⟩

private theorem solve_retains {cap : Nat} {q : Source} {b : Bool} (prior : SignedCount.solve cap q = some b) :
    solve cap q = some b := by
  cases first : run q with
  | none =>
    have old : SignedCount.run q = none := by
      cases check : SignedCount.run q with
      | none => rfl
      | some c =>
        have preserved := run_retains check
        rw [first] at preserved
        contradiction
    have rest : Core.solve cap q = some b := by simpa [SignedCount.solve,old] using prior
    simp [solve,first,rest]
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((run_exact first).trans (SignedCount.solve_exact prior).symm)
    simp [solve,first,eq]

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (prior : SignedCount.solveCNF cap f = some b) :
    solveCNF cap f = some b := by
  cases first : finish f with
  | none =>
    obtain ⟨q,recognized,ready⟩ := Option.bind_eq_some_iff.mp prior
    simpa [solveCNF,first,fromSource,recognized] using solve_retains ready
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((finish_exact first).trans (SignedCount.solveCNF_exact prior).symm)
    simp [solveCNF,first,eq]

private abbrev C := encCNF
private abbrev S := encPair C (encList (encList encNat))
private abbrev O := encOption encBool

theorem finish_poly : ComputableInPolyTime finish C O :=
  BinaryTorsoPath.Mixed.orElse_poly binary_poly (binary_poly.comp CanonicalResidual.BinaryClauseMinimum.close_poly)

theorem reduced_poly : ComputableInPolyTime reduced C O :=
  BinaryTorsoPath.Mixed.orElse_poly binary_poly (finish_poly.comp SignedIncidence.ComponentCount.stabilize_poly)

theorem run_poly : ComputableInPolyTime run S O :=
  (optionElimWithInput (body := fun (_ : Source) f => reduced f) PolarQuotient.compile_poly (const none)
    (reduced_poly.comp (snd S C))).of_enc_eq (fun q => by cases ready : PolarQuotient.compile q <;> simp [run,ready])

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly run_poly (Core.solve_poly cap)

private theorem fromSource_poly (cap : Nat) : ComputableInPolyTime (fromSource cap) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) q => solve cap q) Entry.recognize_poly (const none)
    ((solve_poly cap).comp (snd C S))).of_enc_eq (fun f => by cases selected : Entry.recognize f <;> simp [fromSource,selected])

theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  BinaryTorsoPath.Mixed.orElse_poly finish_poly (fromSource_poly cap)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.BinaryMinimum
