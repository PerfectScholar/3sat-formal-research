import BooleanWitnessAlgebra

/-! Lower bounds for polynomial witnesses in the given Boolean coordinates. -/

namespace BooleanWitnessDegree

open AffinePivotDefect BooleanWitnessAlgebra Finset

def runningProduct {n : Nat} (x : Finset (Fin n)) (r : Nat) : F₂ :=
  if ∀ i : Fin n, i.val < r → i ∈ x then 1 else 0

def ValidChain {n : Nat} (x : Finset (Fin n)) (y : Nat → F₂) : Prop :=
  y 0 = 1 ∧ ∀ j : Fin n, if j ∈ x then y (j.val + 1) = y j.val else y (j.val + 1) = 0

private theorem prefix_succ {n : Nat} (x : Finset (Fin n)) (j : Fin n) :
    runningProduct x (j.val + 1) = if j ∈ x then runningProduct x j.val else 0 := by
  have split :
      (∀ i : Fin n, i.val < j.val + 1 → i ∈ x) ↔
        (∀ i : Fin n, i.val < j.val → i ∈ x) ∧ j ∈ x := by
    constructor
    · intro all
      exact ⟨fun i hi => all i (by omega), all j (by omega)⟩
    · rintro ⟨prior, current⟩ i hi
      by_cases early : i.val < j.val
      · exact prior i early
      · have same : i = j := Fin.ext (by omega)
        simpa [same] using current
  by_cases present : j ∈ x <;>
    simp only [runningProduct, split, present, and_true, and_false, ite_true, ite_false]

theorem valid_prefix {n : Nat} (x : Finset (Fin n)) : ValidChain x (runningProduct x) := by
  constructor
  · simp [runningProduct]
  · intro j
    rw [prefix_succ]
    split <;> rfl

theorem unique_prefix {n : Nat} (x : Finset (Fin n)) {y : Nat → F₂}
    (valid : ValidChain x y) (r : Nat) (inRange : r ≤ n) : y r = runningProduct x r := by
  induction r with
  | zero => simpa [runningProduct] using valid.1
  | succ r ih =>
    have hr : r < n := by omega
    let j : Fin n := ⟨r, hr⟩
    change y (j.val + 1) = runningProduct x (j.val + 1)
    have prior : y j.val = runningProduct x j.val := ih (by omega)
    rw [prefix_succ]
    have row := valid.2 j
    by_cases present : j ∈ x
    · simp only [present, ite_true] at row ⊢
      exact row.trans prior
    · simpa only [present, ite_false] using row

theorem prefix_end {n : Nat} (x : Finset (Fin n)) :
    runningProduct x n = evaluate (monomial univ 1) x := by
  rw [runningProduct, evaluate_monomial]
  have all : (∀ i : Fin n, i.val < n → i ∈ x) ↔ univ ⊆ x := by
    constructor
    · intro h i _
      exact h i i.isLt
    · intro h i _
      exact h (mem_univ i)
  simp only [all]

theorem chain_terminal_degree_lower {n k : Nat} (p : Coefficients (Fin n))
    (degree : DegreeLE p k) (valid : ∀ x : Finset (Fin n),
      ∃ y : Nat → F₂, ValidChain x y ∧ y n = evaluate p x) : n ≤ k := by
  have same : p = monomial univ 1 := by
    apply evaluate_injective
    funext x
    obtain ⟨y, holds, output⟩ := valid x
    change evaluate p x = evaluate (monomial univ 1) x
    rw [← output, unique_prefix x holds n le_rfl, prefix_end]
  by_contra! tooSmall
  have vanishes := degree univ (by simpa using tooSmall)
  exact one_ne_zero (show (1 : F₂) = 0 by rwa [same, monomial, ite_eq_left rfl] at vanishes)

theorem chain_terminal_degree_exact (n k : Nat) :
    (∃ p : Coefficients (Fin n), DegreeLE p k ∧ ∀ x : Finset (Fin n),
      ∃ y : Nat → F₂, ValidChain x y ∧ y n = evaluate p x) ↔ n ≤ k := by
  constructor
  · rintro ⟨p, degree, valid⟩
    exact chain_terminal_degree_lower p degree valid
  · intro enough
    refine ⟨monomial univ 1, ?_, fun x => ⟨runningProduct x, valid_prefix x, prefix_end x⟩⟩
    intro s large
    apply monomial_degree univ 1 s
    simpa using lt_of_le_of_lt enough large

def gateSupport {n : Nat} (i : Fin n) : Finset (Fin n × Bool) :=
  {(i, false), (i, true)}

def GateValid {n : Nat} (x : Finset (Fin n × Bool)) (y : Fin n → F₂) : Prop :=
  ∀ i, if (i, false) ∈ x then
    y i = (if (i, true) ∈ x then 1 else 0)
  else y i = 0

theorem independent_gates_degree_exact (n k : Nat) :
    (∃ p : Fin n → Coefficients (Fin n × Bool), (∀ i, DegreeLE (p i) k) ∧
      ∀ x, GateValid x (fun i => evaluate (p i) x)) ↔ n = 0 ∨ 2 ≤ k := by
  have card (i : Fin n) : (gateSupport i).card = 2 := by simp [gateSupport]
  have expected (i : Fin n) (x : Finset (Fin n × Bool)) :
      evaluate (monomial (gateSupport i) 1) x =
        if (i, false) ∈ x then (if (i, true) ∈ x then 1 else 0) else 0 := by
    rw [evaluate_monomial]
    by_cases left : (i, false) ∈ x <;> by_cases right : (i, true) ∈ x <;>
      simp [gateSupport, insert_subset_iff, left, right]
  constructor
  · rintro ⟨p, low, valid⟩
    by_cases empty : n = 0
    · exact Or.inl empty
    · right
      let i : Fin n := ⟨0, Nat.pos_of_ne_zero empty⟩
      have same : p i = monomial (gateSupport i) 1 := by
        apply evaluate_injective
        funext x
        change evaluate (p i) x = evaluate (monomial (gateSupport i) 1) x
        rw [expected]
        have gate := valid x i
        split <;> rename_i active <;> simpa [active] using gate
      by_contra! tooSmall
      have vanishes := low i (gateSupport i) (by rw [card]; exact tooSmall)
      exact one_ne_zero (show (1 : F₂) = 0 by rwa [same, monomial, ite_eq_left rfl] at vanishes)
  · intro enough
    refine ⟨fun i => monomial (gateSupport i) 1, ?_, ?_⟩
    · intro i s large
      apply monomial_degree _ _ s
      rcases enough with empty | degree
      · have positive := i.isLt
        omega
      · rw [card]
        exact lt_of_le_of_lt degree large
    · intro x i
      change if (i, false) ∈ x then
        evaluate (monomial (gateSupport i) 1) x = (if (i, true) ∈ x then 1 else 0)
      else evaluate (monomial (gateSupport i) 1) x = 0
      rw [expected]
      split <;> rfl

end BooleanWitnessDegree

#print axioms BooleanWitnessDegree.unique_prefix
#print axioms BooleanWitnessDegree.chain_terminal_degree_exact
#print axioms BooleanWitnessDegree.independent_gates_degree_exact
