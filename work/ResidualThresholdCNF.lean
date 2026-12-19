import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-! A linear-size, uniquely extending three-clause-width comparator. The
    variables are the input bits and one output for each suffix comparator. -/

namespace ResidualThresholdCNF

open Cslib.Logic.PL

def andGate {V : Type} (out : V) (x y : Literal V) : CNF V :=
  [[x.negate, y.negate, (out, true)], [(out, false), x], [(out, false), y]]

def orGate {V : Type} (out : V) (x y : Literal V) : CNF V :=
  [[x, y, (out, false)], [(out, true), x.negate], [(out, true), y.negate]]

theorem andGate_eval {V : Type} (σ : V → Bool) (out : V) (x y : Literal V) :
    (andGate out x y).eval σ = true ↔ σ out = (x.eval σ && y.eval σ) := by
  simp only [andGate, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_negate, Literal.eval_mk]
  generalize σ out = outBit
  generalize x.eval σ = xBit
  generalize y.eval σ = yBit
  cases outBit <;> cases xBit <;> cases yBit <;> decide

theorem orGate_eval {V : Type} (σ : V → Bool) (out : V) (x y : Literal V) :
    (orGate out x y).eval σ = true ↔ σ out = (x.eval σ || y.eval σ) := by
  simp only [orGate, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_negate, Literal.eval_mk]
  generalize σ out = outBit
  generalize x.eval σ = xBit
  generalize y.eval σ = yBit
  cases outBit <;> cases xBit <;> cases yBit <;> decide

def word : (width : Nat) → (Fin width → Bool) → BitVec width
  | 0, _ => 0
  | n + 1, x => BitVec.cons (x (Fin.last n)) (word n (x ∘ Fin.castSucc))

theorem word_bit (n : Nat) (x : Fin n → Bool) (i : Fin n) :
    (word n x).getLsbD i.val = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (BitVec.cons (x (Fin.last n)) (word n (x ∘ Fin.castSucc))).getLsbD n = x (Fin.last n)
      rw [BitVec.getLsbD_cons, ite_eq_left rfl]
    · have ne : j.val ≠ n := by omega
      simpa [word, BitVec.getLsbD_cons, ne, Function.comp_def] using ih (x ∘ Fin.castSucc) j

theorem word_injective (n : Nat) : Function.Injective (word n) := by
  intro x y eq
  funext i
  rw [← word_bit n x i, eq, word_bit n y i]

def wordEquiv (n : Nat) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := (word n x).toFin
  invFun v i := (BitVec.ofFin v).getLsbD i.val
  left_inv x := funext (word_bit n x)
  right_inv v := by
    apply Fin.ext
    change (word n (fun i => (BitVec.ofFin v).getLsbD i.val)).toNat = (BitVec.ofFin v).toNat
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact word_bit n _ ⟨i, hi⟩

abbrev LocalVar (n : Nat) := Fin n ⊕ Fin (n + 1)

def embed {n : Nat} : LocalVar n → LocalVar (n + 1) :=
  Sum.map Fin.castSucc Fin.castSucc

def input {n : Nat} (i : Fin n) : LocalVar n := .inl i
def gate {n : Nat} (i : Fin (n + 1)) : LocalVar n := .inr i
def output (n : Nat) : LocalVar n := gate (Fin.last n)

def smaller (n bound : Nat) : Nat :=
  if bound ≤ 2 ^ n then bound else bound - 2 ^ n

def comparator : (n : Nat) → Nat → CNF (LocalVar n)
  | 0, bound => [[(output 0, decide (0 < bound))]]
  | n + 1, bound =>
    (comparator n (smaller n bound)).relabel embed ++
      (if bound ≤ 2 ^ n then andGate else orGate)
        (output (n + 1)) (input (Fin.last n), false) (embed (output n), true)

def complete : (n : Nat) → Nat → (Fin n → Bool) → LocalVar n → Bool
  | 0, _, x, .inl i => x i
  | 0, bound, _, .inr _ => decide (0 < bound)
  | _n + 1, _, x, .inl i => x i
  | n + 1, bound, x, .inr j =>
    Fin.lastCases (decide ((word (n + 1) x).toNat < bound))
      (fun k => complete n (smaller n bound) (x ∘ Fin.castSucc) (gate k)) j

@[simp] theorem complete_input (n bound : Nat) (x : Fin n → Bool) (i : Fin n) :
    complete n bound x (input i) = x i := by cases n <;> rfl

@[simp] theorem complete_output (n bound : Nat) (x : Fin n → Bool) :
    complete n bound x (output n) = decide ((word n x).toNat < bound) := by
  cases n <;> simp [complete, output, gate, word]

@[simp] theorem complete_embed (n bound : Nat) (x : Fin (n + 1) → Bool) (v : LocalVar n) :
    complete (n + 1) bound x (embed v) =
      complete n (smaller n bound) (x ∘ Fin.castSucc) v := by
  cases v with
  | inl i =>
    change complete (n + 1) bound x (input i.castSucc) =
      complete n (smaller n bound) (x ∘ Fin.castSucc) (input i)
    simp
  | inr i => simp [embed, complete, gate]

private theorem word_comparison (n bound : Nat) (x : Fin (n + 1) → Bool) :
    decide ((word (n + 1) x).toNat < bound) =
      if bound ≤ 2 ^ n then
        (!x (Fin.last n) && decide ((word n (x ∘ Fin.castSucc)).toNat < smaller n bound))
      else
        (!x (Fin.last n) || decide ((word n (x ∘ Fin.castSucc)).toNat < smaller n bound)) := by
  have size := (word n (x ∘ Fin.castSucc)).isLt
  simp only [word, BitVec.toNat_cons', Nat.shiftLeft_eq]
  by_cases threshold : bound ≤ 2 ^ n
  · cases x (Fin.last n)
    · simp [smaller, threshold]
    · simp [smaller, threshold]
      omega
  · cases x (Fin.last n) <;> simp [smaller, threshold] <;> omega

theorem comparator_eval (n bound : Nat) (σ : LocalVar n → Bool) :
    (comparator n bound).eval σ = true ↔
      σ = complete n bound (fun i => σ (input i)) := by
  induction n generalizing bound with
  | zero =>
    simp only [comparator, CNF.eval_cons, Clause.eval_cons, CNF.eval_nil, Clause.eval_nil,
      Bool.or_false, Bool.and_true, Literal.eval_eq_true_iff]
    constructor
    · intro h
      apply funext
      intro v
      cases v with
      | inl i => exact Fin.elim0 i
      | inr i =>
        have atZero : i = Fin.last 0 := by apply Fin.ext; simp
        subst i
        exact h
    · intro h
      exact congrFun h (output 0)
  | succ n ih =>
    let x : Fin (n + 1) → Bool := fun i => σ (input i)
    let done := complete (n + 1) bound x
    let tailDone := complete n (smaller n bound) (x ∘ Fin.castSucc)
    have child :
        (comparator n (smaller n bound)).eval (σ ∘ embed) = true ↔
          (σ ∘ embed) = tailDone := ih (smaller n bound) (σ ∘ embed)
    have glue : σ = done ↔ (σ ∘ embed) = tailDone ∧ σ (output (n + 1)) = done (output (n + 1)) := by
      constructor
      · intro equal
        exact ⟨funext (fun v => (congrFun equal (embed v)).trans (complete_embed n bound x v)),
          congrFun equal _⟩
      · rintro ⟨lower, top⟩
        funext v
        cases v with
        | inl i => exact (complete_input (n + 1) bound x i).symm
        | inr i =>
          refine Fin.lastCases top (fun j => ?_) i
          exact (congrFun lower (gate j)).trans (complete_embed n bound x (gate j)).symm
    change (comparator (n + 1) bound).eval σ = true ↔ σ = done
    rw [glue]
    simp only [comparator, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true, child]
    apply and_congr_right
    intro lower
    have lowerOut : σ (embed (output n)) =
        decide ((word n (x ∘ Fin.castSucc)).toNat < smaller n bound) :=
      (congrFun lower (output n)).trans (complete_output n _ _)
    have topOut : done (output (n + 1)) = _ :=
      (complete_output (n + 1) bound x).trans (word_comparison n bound x)
    have highTest : (σ (input (Fin.last n)) == false) = !(x (Fin.last n)) := by
      change (x (Fin.last n) == false) = !(x (Fin.last n))
      cases x (Fin.last n) <;> rfl
    by_cases h : bound ≤ 2 ^ n
    · rw [ite_eq_left h, andGate_eval, topOut, ite_eq_left h, Literal.eval_mk, Literal.eval_mk, highTest, lowerOut]
      simp
    · rw [ite_eq_right h, orGate_eval, topOut, ite_eq_right h, Literal.eval_mk, Literal.eval_mk, highTest, lowerOut]
      simp

theorem comparator_length (n bound : Nat) : (comparator n bound).length = 3 * n + 1 := by
  induction n generalizing bound with
  | zero => rfl
  | succ n ih =>
    simp only [comparator, List.length_append, CNF.relabel, List.length_map, ih]
    split <;> simp [andGate, orGate] <;> omega

def WidthThree {V : Type} (f : CNF V) : Prop := ∀ c ∈ f, c.length ≤ 3

theorem comparator_width (n bound : Nat) : WidthThree (comparator n bound) := by
  induction n generalizing bound with
  | zero => simp [WidthThree, comparator]
  | succ n ih =>
    intro clause member
    simp only [comparator, List.mem_append, CNF.relabel, List.mem_map] at member
    rcases member with ⟨old, included, rfl⟩ | tail
    · simpa [Clause.relabel] using ih (smaller n bound) old included
    · split at tail <;> simpa [andGate, orGate] using
        (show clause.length ≤ 3 from by
          rcases List.mem_cons.mp tail with rfl | tail
          · simp
          · rcases List.mem_cons.mp tail with rfl | tail
            · simp
            · have eq := List.mem_singleton.mp tail
              subst clause
              simp)

end ResidualThresholdCNF

#print axioms ResidualThresholdCNF.wordEquiv
#print axioms ResidualThresholdCNF.comparator_eval
#print axioms ResidualThresholdCNF.comparator_length
#print axioms ResidualThresholdCNF.comparator_width
