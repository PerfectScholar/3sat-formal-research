import ResidualBatchSeparatorSchedule

/-! Count candidate component tests and all scheduled assignments across the structural recursion. -/
namespace CanonicalResidual.BatchSeparators

open Cslib.Logic.PL Finset
open scoped BigOperators

def localLimit (k n : Nat) : Nat := k*(n+1)^k + 2^k

def checks (k : Nat) : Nat → Key → Nat
  | 0, _ => 0
  | fuel+1, f =>
    let offered := (candidates f k).length
    match choose f k with
    | none => offered
    | some D => offered + D.powerset.card + ∑ bits ∈ D.powerset,
      let child := residual f D bits
      ∑ S ∈ Components.blocks child, checks k fuel (Components.part child S)

theorem checks_le (k fuel n : Nat) (f : Key) (size : (vars f).card ≤ n) :
    checks k fuel f ≤ localLimit k n * visits k fuel f := by
  induction fuel generalizing f with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    unfold checks visits
    have offered := (candidate_budget f k).trans
      (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.succ_le_succ size) k))
    cases picked : choose f k with
    | none =>
      rw [Nat.mul_one]
      exact offered.trans (Nat.le_add_right _ _)
    | some D =>
      have phase : D.powerset.card ≤ 2^k := by
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by decide) (choose_spec picked).1.2.2
      rw [Nat.mul_add,Nat.mul_one,Finset.mul_sum]
      apply Nat.add_le_add (Nat.add_le_add offered phase)
      apply Finset.sum_le_sum
      intro bits _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S listed
      apply ih
      rw [Components.vars_part listed]
      exact (Finset.card_le_card (Components.block_within listed)).trans
        ((Finset.card_le_card ((vars_residual f D bits).trans Finset.sdiff_subset)).trans size)

theorem solve_checks (k : Nat) (f : Key) :
    (∑ S ∈ Components.blocks f, checks k S.card (Components.part f S)) ≤
      localLimit k (vars f).card * (vars f).card^(k+1) := by
  calc
    _ ≤ ∑ S ∈ Components.blocks f, localLimit k (vars f).card * visits k S.card (Components.part f S) := by
      apply Finset.sum_le_sum
      intro S listed
      apply checks_le
      rw [Components.vars_part listed]
      exact Finset.card_le_card (Components.block_within listed)
    _ = localLimit k (vars f).card * (∑ S ∈ Components.blocks f, visits k S.card (Components.part f S)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (solve_schedule k f)

private def phasewiseFixture : Key := {
  {(0,true),(1,true),(2,true)}, {(0,true),(3,true),(4,true)},
  {(0,false),(2,true),(3,true)}, {(0,false),(4,true),(1,true)}
}

set_option maxRecDepth 4096 in
theorem shadow_screen_incomplete :
    ∃ (f : Key) (v : Nat), v ∈ vars f ∧ BalancedComponents.Balanced f v ∧ ¬ Balanced f {v} := by
  exact ⟨phasewiseFixture,0,by decide,by decide,by decide⟩

end CanonicalResidual.BatchSeparators

#print axioms CanonicalResidual.BatchSeparators.solve_checks
#print axioms CanonicalResidual.BatchSeparators.shadow_screen_incomplete
