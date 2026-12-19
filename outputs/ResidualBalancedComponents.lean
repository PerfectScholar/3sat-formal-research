import ResidualComponents

/-! One balanced vertex assignment decomposes both residuals into smaller components. -/
namespace CanonicalResidual.BalancedComponents

open Cslib Cslib.Complexity Cslib.Logic.PL Finset
open scoped BigOperators

def Balanced (f : Key) (v : Nat) : Prop :=
  ∀ b : Bool, ∀ S ∈ Components.blocks (restrict f v b), 2*S.card ≤ (vars f).card

instance (f : Key) (v : Nat) : Decidable (Balanced f v) := by
  unfold Balanced
  infer_instance

def choose (f : Key) : Option Nat := ((vars f).sort (· ≤ ·)).find? fun v => decide (Balanced f v)

theorem choose_spec {f : Key} {v : Nat} (picked : choose f = some v) :
    v ∈ vars f ∧ Balanced f v := by
  have present := List.mem_of_find?_eq_some picked
  exact ⟨(Finset.mem_sort _).mp present,
    of_decide_eq_true (List.find?_some (p := fun v => decide (Balanced f v)) picked)⟩

theorem choose_exists {f : Key} {v : Nat} (used : v ∈ vars f) (valid : Balanced f v) :
    (choose f).isSome := by
  cases status : choose f with
  | none =>
    unfold choose at status
    have denied := (List.find?_eq_none.mp status) v ((Finset.mem_sort _).mpr used)
    simp [valid] at denied
  | some => rfl

theorem choose_budget (f : Key) : ((vars f).sort (· ≤ ·)).length = (vars f).card := by simp

theorem quadratic_mass {f : Key} {v : Nat} (used : v ∈ vars f) (valid : Balanced f v) :
    (∑ S ∈ Components.blocks (restrict f v false), S.card^2) +
      (∑ S ∈ Components.blocks (restrict f v true), S.card^2) ≤
        (vars f).card*((vars f).card-1) := by
  let n := (vars f).card
  have branch (b : Bool) :
      (∑ S ∈ Components.blocks (restrict f v b), S.card^2) ≤ (n/2)*(n-1) := by
    calc
      _ ≤ ∑ S ∈ Components.blocks (restrict f v b), S.card*(n/2) := by
        apply Finset.sum_le_sum
        intro S listed
        have small : S.card ≤ n/2 := by
          have h : 2*S.card ≤ n := valid b S listed
          omega
        exact pow_two S.card ▸ Nat.mul_le_mul_left _ small
      _ = (vars (restrict f v b)).card*(n/2) := by rw [← Finset.sum_mul,Components.blocks_card]
      _ ≤ _ := by
        have smaller : (vars (restrict f v b)).card < n := vars_restrict_lt f used b
        simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (n/2)
          (show (vars (restrict f v b)).card ≤ n-1 by omega)
  calc
    _ ≤ (n/2)*(n-1)+(n/2)*(n-1) := Nat.add_le_add (branch false) (branch true)
    _ = ((n/2)+(n/2))*(n-1) := by rw [Nat.add_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def solvePiece (cap : Nat) : Nat → Key → Bool
  | 0, f => TailCoverage.solveKey cap f
  | fuel+1, f =>
    match choose f with
    | none => TailCoverage.solveKey cap f
    | some v =>
      let branch (bit : Bool) :=
        let child := restrict f v bit
        decide ((∅ : Row) ∉ child ∧
          ∀ S ∈ Components.blocks child, solvePiece cap fuel (Components.part child S) = true)
      branch false || branch true

theorem solvePiece_correct (cap fuel : Nat) (f : Key) :
    solvePiece cap fuel f = true ↔ Sat f := by
  induction fuel generalizing f with
  | zero => exact TailCoverage.solveKey_correct cap f
  | succ fuel ih =>
    unfold solvePiece
    cases picked : choose f with
    | none => simpa only [picked] using TailCoverage.solveKey_correct cap f
    | some v =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,ih,← Components.sat_iff]
      exact (sat_split f v).symm

def solve (cap : Nat) (f : Key) : Bool :=
  decide ((∅ : Row) ∉ f ∧
    ∀ S ∈ Components.blocks f, solvePiece cap S.card (Components.part f S) = true)

theorem solve_correct (cap : Nat) (f : Key) : solve cap f = true ↔ Sat f := by
  simp only [solve,decide_eq_true_eq,solvePiece_correct]
  exact (Components.sat_iff f).symm

def visits : Nat → Key → Nat
  | 0, _ => 1
  | fuel+1, f =>
    match choose f with
    | none => 1
    | some v =>
      let branch (bit : Bool) :=
        let child := restrict f v bit
        ∑ S ∈ Components.blocks child, visits fuel (Components.part child S)
      1 + branch false + branch true

theorem visits_bound (fuel : Nat) (f : Key) : visits fuel f ≤ max 1 ((vars f).card^2) := by
  induction fuel generalizing f with
  | zero => exact le_max_left _ _
  | succ fuel ih =>
    unfold visits
    cases picked : choose f with
    | none => exact le_max_left _ _
    | some v =>
      obtain ⟨active,balanced⟩ := choose_spec picked
      have positive : 0 < (vars f).card := Finset.card_pos.mpr ⟨v,active⟩
      have branch (b : Bool) :
          (∑ S ∈ Components.blocks (restrict f v b), visits fuel (Components.part (restrict f v b) S)) ≤
          ∑ S ∈ Components.blocks (restrict f v b), S.card^2 := by
        apply Finset.sum_le_sum
        intro S listed
        have h := ih (Components.part (restrict f v b) S)
        rw [Components.vars_part listed] at h
        have lower : 1 ≤ S.card := Finset.card_pos.mpr (Components.block_nonempty listed)
        have sq : 1 ≤ S.card ^ 2 := by
          rw [pow_two]
          exact Nat.mul_le_mul lower lower
        exact h.trans_eq (max_eq_right sq)
      have mass := quadratic_mass active balanced
      have eq : (vars f).card * ((vars f).card-1) + (vars f).card = (vars f).card^2 := by
        rw [← Nat.mul_succ,show ((vars f).card-1).succ = (vars f).card by omega,pow_two]
      have total := Nat.add_le_add (branch false) (branch true)
      change 1 + (∑ S ∈ Components.blocks (restrict f v false), visits fuel (Components.part (restrict f v false) S)) +
        (∑ S ∈ Components.blocks (restrict f v true), visits fuel (Components.part (restrict f v true) S)) ≤ _
      exact (show _ ≤ (vars f).card^2 by omega).trans (le_max_right _ _)

theorem solve_schedule (f : Key) :
    (∑ S ∈ Components.blocks f, visits S.card (Components.part f S)) ≤ (vars f).card^2 := by
  calc
    _ ≤ ∑ S ∈ Components.blocks f, S.card*(vars f).card := by
      apply Finset.sum_le_sum
      intro S listed
      have byPiece := visits_bound S.card (Components.part f S)
      rw [Components.vars_part listed,pow_two] at byPiece
      have pos : 1 ≤ S.card := Finset.card_pos.mpr (Components.block_nonempty listed)
      rw [max_eq_right (Nat.mul_le_mul pos pos : 1 ≤ S.card*S.card)] at byPiece
      exact byPiece.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (Components.block_within listed)))
    _ = _ := by rw [← Finset.sum_mul,Components.blocks_card,pow_two]

def decideWithBalancedComponents (cap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) &&
    solve cap (encode (Obligation.preprocess rows))

theorem decideWithBalancedComponents_correct (cap : Nat) (rows : CNF Nat) :
    decideWithBalancedComponents cap rows = true ↔ rows ∈ ThreeSAT := by
  change (rows.all _ && _) = true ↔ (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,solve_correct,
    sat_encode,Obligation.preprocess_sat]

end CanonicalResidual.BalancedComponents

#print axioms CanonicalResidual.BalancedComponents.quadratic_mass
#print axioms CanonicalResidual.BalancedComponents.solve_schedule
#print axioms CanonicalResidual.BalancedComponents.decideWithBalancedComponents_correct
