import ResidualBatchSeparators

/-! Exact conditioning and the budget for fixed-width separators. -/
namespace CanonicalResidual.BatchSeparators

open Cslib Cslib.Complexity Cslib.Logic.PL Finset
open scoped BigOperators

theorem batch_mass {f : Key} {D : Finset Nat} {k : Nat}
    (active : D ⊆ vars f) (small : D.card ≤ k) (valid : Balanced f D) :
    (∑ bits ∈ D.powerset, ∑ S ∈ Components.blocks (residual f D bits), S.card^(k+1)) ≤
      (vars f).card^k*((vars f).card-D.card) := by
  let n := (vars f).card
  have branch (bits : Finset Nat) :
      (∑ S ∈ Components.blocks (residual f D bits), S.card^(k+1)) ≤ (n/2)^k*(n-D.card) := by
    calc
      _ ≤ ∑ S ∈ Components.blocks (residual f D bits), S.card*(n/2)^k := by
        apply Finset.sum_le_sum
        intro S listed
        have half : S.card ≤ n/2 := by
          have h : 2*S.card ≤ n := child_half valid listed
          omega
        rw [pow_succ,Nat.mul_comm (S.card^k) S.card]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left half _)
      _ = (vars (residual f D bits)).card*(n/2)^k := by
        rw [← Finset.sum_mul,Components.blocks_card]
      _ ≤ _ := by
        have size := Finset.card_le_card (vars_residual f D bits)
        rw [Finset.card_sdiff_of_subset active] at size
        simpa only [Nat.mul_comm] using Nat.mul_le_mul_left ((n/2)^k) size
  calc
    _ ≤ ∑ _bits ∈ D.powerset, (n/2)^k*(n-D.card) := Finset.sum_le_sum fun b _ => branch b
    _ = 2^D.card*((n/2)^k*(n-D.card)) := by simp
    _ ≤ 2^k*((n/2)^k*(n-D.card)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)
    _ = (2*(n/2))^k*(n-D.card) := by rw [← Nat.mul_assoc,← mul_pow]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

def solvePiece (k cap : Nat) : Nat → Key → Bool
  | 0, f => BalancedComponents.solvePiece cap (vars f).card f
  | fuel+1, f =>
    match choose f k with
    | none => BalancedComponents.solvePiece cap (vars f).card f
    | some D => decide (∃ bits ∈ D.powerset,
      let child := residual f D bits
      (∅ : Row) ∉ child ∧
        ∀ S ∈ Components.blocks child, solvePiece k cap fuel (Components.part child S) = true)

theorem solvePiece_correct (k cap fuel : Nat) (f : Key) : solvePiece k cap fuel f = true ↔ Sat f := by
  induction fuel generalizing f with
  | zero => exact BalancedComponents.solvePiece_correct cap _ f
  | succ fuel ih =>
    unfold solvePiece
    cases picked : choose f k with
    | none => simpa only [picked] using BalancedComponents.solvePiece_correct cap _ f
    | some D =>
      simp only [decide_eq_true_eq,ih,← Components.sat_iff]
      exact (sat_iff_assignments f D).symm

def solve (k cap : Nat) (f : Key) : Bool :=
  decide ((∅ : Row) ∉ f ∧
    ∀ S ∈ Components.blocks f, solvePiece k cap S.card (Components.part f S) = true)

theorem solve_correct (k cap : Nat) (f : Key) : solve k cap f = true ↔ Sat f := by
  simp only [solve,decide_eq_true_eq,solvePiece_correct]
  exact (Components.sat_iff f).symm

def visits (k : Nat) : Nat → Key → Nat
  | 0, _ => 1
  | fuel+1, f =>
    match choose f k with
    | none => 1
    | some D => 1 + ∑ bits ∈ D.powerset,
      let child := residual f D bits
      ∑ S ∈ Components.blocks child, visits k fuel (Components.part child S)

private theorem pow_positive {a : Nat} (pos : 0 < a) (k : Nat) : 1 ≤ a^k :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt pos))

theorem visits_bound (k fuel : Nat) (f : Key) : visits k fuel f ≤ max 1 ((vars f).card^(k+1)) := by
  induction fuel generalizing f with
  | zero => exact le_max_left _ _
  | succ fuel ih =>
    unfold visits
    cases picked : choose f k with
    | none => exact le_max_left _ _
    | some D =>
      obtain ⟨⟨active,pos,small⟩,valid⟩ := choose_spec picked
      let n := (vars f).card
      have dBound : D.card ≤ n := Finset.card_le_card active
      have positive : 0 < n := pos.trans_le dBound
      have total : (∑ bits ∈ D.powerset,
          ∑ S ∈ Components.blocks (residual f D bits),
            visits k fuel (Components.part (residual f D bits) S)) ≤ n^k*(n-D.card) := by
        refine Finset.sum_le_sum (fun bits _ => ?_) |>.trans (batch_mass active small valid)
        apply Finset.sum_le_sum
        intro S listed
        have h := ih (Components.part (residual f D bits) S)
        rw [Components.vars_part listed] at h
        exact h.trans_eq (max_eq_right (pow_positive (Finset.card_pos.mpr (Components.block_nonempty listed)) _))
      apply le_trans _ (le_max_right 1 (n^(k+1)))
      change 1 + (∑ bits ∈ D.powerset,
        ∑ S ∈ Components.blocks (residual f D bits),
          visits k fuel (Components.part (residual f D bits) S)) ≤ n^(k+1)
      calc
        _ ≤ 1+n^k*(n-D.card) := Nat.add_le_add_left total 1
        _ ≤ n^k+n^k*(n-D.card) := Nat.add_le_add_right (pow_positive positive k) _
        _ = n^k*(n-D.card+1) := by rw [Nat.mul_succ,Nat.add_comm]
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)

theorem solve_schedule (k : Nat) (f : Key) :
    (∑ S ∈ Components.blocks f, visits k S.card (Components.part f S)) ≤ (vars f).card^(k+1) := by
  calc
    _ ≤ ∑ S ∈ Components.blocks f, S.card*(vars f).card^k := by
      apply Finset.sum_le_sum
      intro S listed
      have h := visits_bound k S.card (Components.part f S)
      rw [Components.vars_part listed,
        max_eq_right (pow_positive (Finset.card_pos.mpr (Components.block_nonempty listed)) _),
        pow_succ,Nat.mul_comm (S.card^k) S.card] at h
      exact h.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Finset.card_le_card (Components.block_within listed)) _))
    _ = _ := by rw [← Finset.sum_mul,Components.blocks_card,pow_succ,Nat.mul_comm]

def decideWithBatchSeparators (k cap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) && solve k cap (encode (Obligation.preprocess rows))

theorem decideWithBatchSeparators_correct (k cap : Nat) (rows : CNF Nat) :
    decideWithBatchSeparators k cap rows = true ↔ rows ∈ ThreeSAT := by
  change (rows.all _ && _) = true ↔ (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,solve_correct,
    sat_encode,Obligation.preprocess_sat]

end CanonicalResidual.BatchSeparators

#print axioms CanonicalResidual.BatchSeparators.batch_mass
#print axioms CanonicalResidual.BatchSeparators.solve_schedule
#print axioms CanonicalResidual.BatchSeparators.decideWithBatchSeparators_correct
