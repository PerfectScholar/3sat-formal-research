import ResidualPhaseCappedParityLower
import ResidualPhaseBudgetResolutionFixture

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Cap.Fixture

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Budget.Fixture (cyclic cyclic_input_bits cyclic_growth cyclic_unchanged measure measure_exact)
open Sparse (leftNames resource)

private def seed : Split := Budget.ofCNF cyclic

private theorem free (f : CNF Nat) (v : Nat) : RightFree (Budget.ofCNF f) v := by
  simp [RightFree,Budget.ofCNF,CNF.vars]

theorem cyclic_credit (credit : Nat) {v : Nat} (active : v ∈ leftNames seed) :
    admissible (resource seed + credit) (seed,v) = true ↔ 1856 ≤ credit := by
  have grow := of_decide_eq_true (List.all_eq_true.mp cyclic_growth.2.2 v active)
  change admissible (resource (Budget.ofCNF cyclic) + credit) (Budget.ofCNF cyclic,v) = true ↔ _
  rw [admissible_iff, Budget.resolve_ofCNF,Budget.resource_ofCNF,Budget.resource_ofCNF,grow]
  simp only [free,true_and]
  omega

private theorem no_bank (f : CNF Nat) : (encSplit (Budget.ofCNF f)).length = resource (Budget.ofCNF f) := by
  have none : (encCNF ([] : CNF Nat)).length = 0 := rfl
  change (encSplit (Budget.ofCNF f)).length =
    (encSplit (Budget.ofCNF f)).length + 8 * (leftCount (Budget.ofCNF f) * (encCNF []).length)
  simp only [none,Nat.mul_zero,Nat.add_zero]

private theorem allowance_ofCNF (f : CNF Nat) : allowance (Budget.ofCNF f) =
    (8 * (encCNF f).length + 12) + (8 * (encCNF f).length + 12) := by
  unfold allowance
  rw [no_bank,Budget.resource_ofCNF]

private theorem seed_limit : allowance seed = 78424 :=
  (allowance_ofCNF cyclic).trans (congrArg (fun L => (8*L+12)+(8*L+12)) cyclic_input_bits)

private theorem seed_resource : resource seed = 39212 :=
  (Budget.resource_ofCNF cyclic).trans (congrArg (fun L => 8*L+12) cyclic_input_bits)

theorem cyclic_auto_progress : (leftNames (prepare seed)).length < (leftNames (Budget.prepare seed)).length := by
  have fits : resource seed + 1856 ≤ allowance seed := by
    rw [seed_resource,seed_limit]
    decide
  have active : 32 ∈ leftNames seed := by decide +kernel
  have allowed : admissible (allowance seed) (seed,32) = true := by
    have h := admissible_iff.mp ((cyclic_credit 1856 active).mpr (Nat.le_refl _))
    exact admissible_iff.mpr ⟨h.1,h.2.trans fits⟩
  rw [prepare,show Budget.prepare seed = seed from cyclic_unchanged]
  cases h : pick (allowance seed) seed with
  | none =>
    have denied : admissible (allowance seed) (seed,32) = false := (pick_none.mp h) 32 active
    cases allowed.symm.trans denied
  | some v => exact saturate_progress h

private def audit (limit : Nat) : CNF Nat → List Nat → Bool
  | _, [] => true
  | f, v::vs =>
    let g := BoundedPivot.output (f,v)
    decide (8 * measure g + 12 ≤ limit) && audit limit g vs

private theorem audit_exact {limit : Nat} {f : CNF Nat} {order : List Nat} (pass : audit limit f order = true) :
    checked limit (Budget.ofCNF f) order = some (Budget.ofCNF (ParityLower.eraseCNF f order)) := by
  induction order generalizing f with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨fits,rest⟩ := Bool.and_eq_true_iff.mp pass
    have yes : admissible limit (Budget.ofCNF f,v) = true := by
      refine admissible_iff.mpr ⟨free f v,?_⟩
      rw [Budget.resolve_ofCNF,Budget.resource_ofCNF,← measure_exact]
      exact of_decide_eq_true fits
    rw [checked,ite_eq_left yes,Budget.resolve_ofCNF]
    exact ih rest

private def firstBlock : List Nat := (List.range 7).map (32+·)

theorem cyclic_seven_steps : checked (allowance seed) seed firstBlock =
    some (Budget.ofCNF (ParityLower.eraseCNF cyclic firstBlock)) := by
  rw [seed_limit]
  exact audit_exact (by decide +kernel)

theorem cyclic_seven_result : (leftNames (Budget.ofCNF (ParityLower.eraseCNF cyclic firstBlock))).length = 14 ∧
    (encCNF (ParityLower.eraseCNF cyclic firstBlock)).length = 6524 := by
  rw [← measure_exact]
  decide +kernel

end CanonicalResidual.PhaseJoin.Neighbourhood.Cap.Fixture

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.Fixture.cyclic_credit
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.Fixture.cyclic_auto_progress
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.Fixture.cyclic_seven_steps
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.Fixture.cyclic_seven_result
