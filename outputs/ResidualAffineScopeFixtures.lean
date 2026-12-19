import ResidualAffineLadder
import ResidualAffineScopeNative
import ResidualAffineScopeNormalized

/-! Check the signed entry on the earlier ladder and a mixed-width affine contradiction. -/
namespace CanonicalResidual.AffineScopes

open Cslib.Logic.PL Cslib.Complexity SupportBlindReduction

private def ladderEquations : XORSAT.System :=
  AffineCertificate.ladderGates.map AffineCertificate.equation

set_option maxRecDepth 16000 in
private theorem ladder_checked : ∀ e ∈ ladderEquations,
    e.vars.Nodup ∧ e.vars.length ≤ 3 ∧ clauses e.vars e.rhs ⊆ Probe.oddLadder := by
  have all : ladderEquations.all (fun e => decide e.vars.Nodup && decide (e.vars.length ≤ 3) &&
      (clauses e.vars e.rhs).all (Probe.oddLadder.contains ·)) = true := by decide
  intro e he
  obtain ⟨shape,rows⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all e he)
  obtain ⟨distinct,width⟩ := Bool.and_eq_true_iff.mp shape
  exact ⟨of_decide_eq_true distinct, of_decide_eq_true width,
    fun _ hr => List.contains_iff_mem.mp (List.all_eq_true.mp rows _ hr)⟩

theorem signed_ladder_entry (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) {g : CNF Nat}
    (presentation : g.Perm (Probe.transform rename flip (native Probe.oddLadder))) :
    tryScopes g = some false := by
  apply tryScopes_rejects
  exact reject_signed_normalized (fun r hr => (Probe.oddLadder_width r hr).le)
    ladder_checked AffineCertificate.ladder_inconsistent rename flip inj presentation

def mixedEquations : XORSAT.System := [⟨[0],true⟩,⟨[0,1],false⟩,⟨[1],false⟩]

def mixedInput : CNF Nat := mixedEquations.flatMap fun e => clauses e.vars e.rhs

private theorem mixed_unsat : ¬ XORSAT.Satisfiable mixedEquations := by
  intro model
  have yes := (XORSAT.solve_eq_true_iff _).mpr model
  have no : XORSAT.solve mixedEquations = false := by decide
  simp [no] at yes

private theorem mixed_width : ∀ r ∈ mixedInput, r.length ≤ 3 := by
  have all : mixedInput.all (fun r => decide (r.length ≤ 3)) = true := by decide
  exact fun r h => of_decide_eq_true (List.all_eq_true.mp all r h)

private theorem mixed_blocks : ∀ e ∈ mixedEquations,
    e.vars.Nodup ∧ e.vars.length ≤ 3 ∧ clauses e.vars e.rhs ⊆ mixedInput := by
  have all : mixedEquations.all (fun e => decide e.vars.Nodup && decide (e.vars.length ≤ 3)) = true := by
    decide
  intro e he
  obtain ⟨distinct,width⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all e he)
  exact ⟨of_decide_eq_true distinct, of_decide_eq_true width,
    fun _ hr => List.mem_flatMap.mpr ⟨e,he,hr⟩⟩

theorem signed_mixed_entry (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) {g : CNF Nat}
    (presentation : g.Perm (Probe.transform rename flip (native mixedInput))) :
    tryScopes g = some false := by
  exact tryScopes_rejects (reject_signed_normalized mixed_width mixed_blocks mixed_unsat rename flip inj presentation)

end CanonicalResidual.AffineScopes

#print axioms CanonicalResidual.AffineScopes.signed_ladder_entry
#print axioms CanonicalResidual.AffineScopes.signed_mixed_entry
