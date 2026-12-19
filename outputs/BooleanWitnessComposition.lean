import BooleanWitnessFactoring

/-! Acyclic gate definitions compose through their uniquely extendible traces. -/

namespace BooleanWitnessComposition

open AffinePivotDefect BooleanWitnessAlgebra BooleanWitnessFactoring
open scoped BigOperators

variable {I : Type}

abbrev Wire (I : Type) (n : Nat) := I ⊕ Fin n

inductive Gate (I : Type) (n : Nat) where
  | zero
  | one
  | literal (variable' : I) (polarity : Bool)
  | andGate (left right : Wire I n)
  | orGate (left right : Wire I n)

def wireValue {n : Nat} (x : I → F₂) (earlier : Fin n → F₂) : Wire I n → F₂ :=
  Sum.elim x earlier

def bitOr (a b : F₂) : F₂ := if a = 1 ∨ b = 1 then 1 else 0

def literalValue (b : F₂) (polarity : Bool) : F₂ := if polarity then b else 1 - b

def Gate.value {n : Nat} (x : I → F₂) (earlier : Fin n → F₂) : Gate I n → F₂
  | .zero => 0
  | .one => 1
  | .literal label polarity => literalValue (x label) polarity
  | .andGate left right => wireValue x earlier left * wireValue x earlier right
  | .orGate left right => bitOr (wireValue x earlier left) (wireValue x earlier right)

def Gate.Guarded {n : Nat} (x : I → F₂) (earlier : Fin n → F₂) (out : F₂) :
    Gate I n → Prop
  | .zero => out = 0
  | .one => out = 1
  | .literal label polarity => out = literalValue (x label) polarity
  | .andGate left right =>
    (wireValue x earlier left = 0 → out = 0) ∧
      (wireValue x earlier left = 1 → out = wireValue x earlier right)
  | .orGate left right =>
    (wireValue x earlier left = 0 → out = wireValue x earlier right) ∧
      (wireValue x earlier left = 1 → out = 1)

theorem Gate.guarded_exact {n : Nat} (x : I → F₂) (earlier : Fin n → F₂)
    (out : F₂) (g : Gate I n) : g.Guarded x earlier out ↔ out = g.value x earlier := by
  cases g with
  | zero => rfl
  | one => rfl
  | literal label polarity => rfl
  | andGate left right =>
    rcases bit_cases (wireValue x earlier left) with h | h <;>
      simp [Gate.Guarded, Gate.value, h]
  | orGate left right =>
    rcases bit_cases (wireValue x earlier left) with hl | hl <;>
      rcases bit_cases (wireValue x earlier right) with hr | hr <;>
      simp [Gate.Guarded, Gate.value, bitOr, hl, hr]

def Gate.rowCount {n : Nat} : Gate I n → Nat
  | .zero | .one | .literal _ _ => 1
  | .andGate _ _ | .orGate _ _ => 2

inductive Circuit (I : Type) : Nat → Type where
  | empty : Circuit I 0
  | append {n : Nat} (earlier : Circuit I n) (gate : Gate I n) : Circuit I (n + 1)

def Circuit.run (x : I → F₂) : {n : Nat} → Circuit I n → Fin n → F₂
  | _, .empty => Fin.elim0
  | _, .append earlier gate =>
    let values := earlier.run x
    Fin.snoc values (gate.value x values)

def Circuit.Trace (x : I → F₂) : {n : Nat} → Circuit I n → (Fin n → F₂) → Prop
  | _, .empty, _ => True
  | _, .append earlier gate, trace =>
    let prior := fun i => trace i.castSucc
    earlier.Trace x prior ∧ trace (Fin.last _) = gate.value x prior

def Circuit.GuardedTrace (x : I → F₂) : {n : Nat} → Circuit I n → (Fin n → F₂) → Prop
  | _, .empty, _ => True
  | _, .append earlier gate, trace =>
    let prior := fun i => trace i.castSucc
    earlier.GuardedTrace x prior ∧ gate.Guarded x prior (trace (Fin.last _))

theorem Circuit.guardedTrace_exact (x : I → F₂) {n : Nat} (c : Circuit I n)
    (trace : Fin n → F₂) : c.GuardedTrace x trace ↔ c.Trace x trace := by
  induction c with
  | empty => rfl
  | append earlier gate ih =>
    simp only [Circuit.GuardedTrace, Gate.guarded_exact, Circuit.Trace, ih]

theorem Circuit.run_trace (x : I → F₂) {n : Nat} (c : Circuit I n) :
    c.Trace x (c.run x) := by
  induction c with
  | empty => trivial
  | append earlier gate ih => simpa [Circuit.Trace, Circuit.run] using ih

theorem Circuit.trace_unique (x : I → F₂) {n : Nat} (c : Circuit I n)
    (trace : Fin n → F₂) (correct : c.Trace x trace) : trace = c.run x := by
  induction c with
  | empty =>
    funext i
    exact Fin.elim0 i
  | @append n earlier gate ih =>
    have prior : (fun i : Fin n => trace i.castSucc) = earlier.run x :=
      ih _ correct.1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Circuit.run, prior] using correct.2
    · simpa [Circuit.run] using congrFun prior j

theorem Circuit.project_exact (x : I → F₂) {n : Nat} (c : Circuit I n)
    (check : (Fin n → F₂) → Prop) :
    (∃ trace, c.Trace x trace ∧ check trace) ↔ check (c.run x) := by
  constructor
  · rintro ⟨trace, valid, passes⟩
    rwa [c.trace_unique x trace valid] at passes
  · exact fun passes => ⟨c.run x, c.run_trace x, passes⟩

theorem Circuit.guarded_project_exact (x : I → F₂) {n : Nat} (c : Circuit I n)
    (check : (Fin n → F₂) → Prop) :
    (∃ trace, c.GuardedTrace x trace ∧ check trace) ↔ check (c.run x) := by
  simp_rw [Circuit.guardedTrace_exact]
  exact c.project_exact x check

def Circuit.rowCount : {n : Nat} → Circuit I n → Nat
  | _, .empty => 0
  | _, .append earlier gate => earlier.rowCount + gate.rowCount

theorem Circuit.rowCount_bound {n : Nat} (c : Circuit I n) : c.rowCount ≤ 2 * n := by
  induction c with
  | empty => simp [Circuit.rowCount]
  | append earlier gate ih =>
    have localBound : gate.rowCount ≤ 2 := by cases gate <;> simp [Gate.rowCount]
    simp only [Circuit.rowCount, Nat.mul_succ]
    omega

def pairDepth : Nat → Nat
  | 0 => 0
  | n + 1 => pairDepth n + 2

theorem pairDepth_eq (n : Nat) : pairDepth n = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairDepth, ih, Nat.mul_succ]

def pairedCircuit : (n : Nat) → (Fin n → I × I) → Circuit I (pairDepth n + 1)
  | 0, _ => .append .empty .one
  | n + 1, pair =>
    let earlier := pairedCircuit n (fun i => pair i.castSucc)
    let lastPair := pair (Fin.last n)
    let withOr := earlier.append (.orGate (.inl lastPair.1) (.inl lastPair.2))
    withOr.append (.andGate (.inr (Fin.last (pairDepth n)).castSucc)
      (.inr (Fin.last (pairDepth n + 1))))

theorem pairedCircuit_value (x : I → F₂) (n : Nat) (pair : Fin n → I × I) :
    (pairedCircuit n pair).run x (Fin.last (pairDepth n)) =
      ∏ i, bitOr (x (pair i).1) (x (pair i).2) := by
  induction n with
  | zero =>
    change @Fin.snoc 0 (fun _ => F₂) Fin.elim0 1 (Fin.last 0) = _
    rw [Fin.snoc_last]
    simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp [pairedCircuit, pairDepth, Circuit.run, Gate.value, wireValue, ih]

theorem pairedCircuit_rowCount (n : Nat) (pair : Fin n → I × I) :
    (pairedCircuit n pair).rowCount = 4 * n + 1 := by
  induction n with
  | zero => simp [pairedCircuit, Circuit.rowCount, Gate.rowCount]
  | succ n ih =>
    simp only [pairedCircuit, Circuit.rowCount, Gate.rowCount, ih, Nat.mul_succ]

private theorem bitOr_pair (n : Nat) (x : Finset (Fin n × Bool)) (i : Fin n) :
    bitOr (bitVector x (i, false)) (bitVector x (i, true)) =
      if (block x i).Nonempty then 1 else 0 := by
  have hasBit : (block x i).Nonempty ↔ (i, false) ∈ x ∨ (i, true) ∈ x := by
    constructor
    · rintro ⟨b, present⟩
      cases b
      · exact Or.inl (mem_block.mp present)
      · exact Or.inr (mem_block.mp present)
    · rintro (left | right)
      · exact ⟨false, mem_block.mpr left⟩
      · exact ⟨true, mem_block.mpr right⟩
  by_cases left : (i, false) ∈ x <;> by_cases right : (i, true) ∈ x <;>
    simp [bitOr, bitVector, hasBit, left, right]

theorem pairedCircuit_factoredValue (n : Nat) (x : Finset (Fin n × Bool)) :
    (pairedCircuit n fun i => ((i, false), (i, true))).run
      (bitVector x) (Fin.last (pairDepth n)) = factoredValue x := by
  rw [pairedCircuit_value, factoredValue]
  simp_rw [bitOr_pair]

theorem pairedCircuit_expansion_lower (n : Nat) (p : Coefficients (Fin n × Bool))
    (represents : ∀ x : Finset (Fin n × Bool), evaluate p x =
      (pairedCircuit n fun i => ((i, false), (i, true))).run
        (bitVector x) (Fin.last (pairDepth n))) :
    (writtenSupports p).card = 3 ^ n := by
  apply paired_support_count n p
  intro x
  exact (represents x).trans (pairedCircuit_factoredValue n x)

end BooleanWitnessComposition

#print axioms BooleanWitnessComposition.Circuit.guarded_project_exact
#print axioms BooleanWitnessComposition.Circuit.rowCount_bound
#print axioms BooleanWitnessComposition.pairDepth_eq
#print axioms BooleanWitnessComposition.pairedCircuit_rowCount
#print axioms BooleanWitnessComposition.pairedCircuit_value
#print axioms BooleanWitnessComposition.pairedCircuit_expansion_lower
