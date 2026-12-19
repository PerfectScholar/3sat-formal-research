import BooleanWitnessComposition
import CslibFrontier.Logics.Propositional.CNF

/-! Exact projection of local gate equations for the native CNF semantics. -/

namespace BooleanWitnessCircuitCNF

open AffinePivotDefect (F₂ bit_cases)
open BooleanWitnessComposition Cslib.Logic.PL

variable {I : Type}

def asBit (b : Bool) : F₂ := if b then 1 else 0

@[simp] theorem asBit_eq_one (b : Bool) : asBit b = 1 ↔ b = true := by
  cases b <;> decide

@[simp] theorem asBit_eq_zero (b : Bool) : asBit b = 0 ↔ b = false := by
  cases b <;> decide

private theorem bitOr_asBit (a b : Bool) : bitOr (asBit a) (asBit b) = asBit (a || b) := by
  cases a <;> cases b <;> decide

private theorem mul_asBit (a b : Bool) : asBit a * asBit b = asBit (a && b) := by
  cases a <;> cases b <;> decide

private theorem literal_asBit (assignment : I → Bool) (lit : Literal I) :
    literalValue (asBit (assignment lit.1)) lit.2 = asBit (lit.eval assignment) := by
  obtain ⟨v, polarity⟩ := lit
  cases polarity <;> cases h : assignment v <;>
    simp only [Literal.eval_mk, h] <;> decide

def inputBits (assignment : I → Bool) : I → F₂ := fun i => asBit (assignment i)

def widen {n : Nat} (i : Fin n) (extra : Nat) : Fin (n + extra) :=
  ⟨i.val, by have := i.isLt; omega⟩

@[simp] theorem widen_succ {n : Nat} (i : Fin n) (extra : Nat) :
    widen i (extra + 1) = (widen i extra).castSucc := rfl

def clauseDepth : Clause I → Nat
  | [] => 0
  | _ :: rest => clauseDepth rest + 2

def appendClause {n : Nat} (base : Circuit I n) :
    (clause : Clause I) → Circuit I ((n + clauseDepth clause) + 1)
  | [] => base.append .zero
  | literal :: rest =>
    let clauseRest := appendClause base rest
    let withLiteral := clauseRest.append (.literal literal.1 literal.2)
    withLiteral.append (.orGate (.inr (Fin.last (n + clauseDepth rest + 1)))
      (.inr (Fin.last (n + clauseDepth rest)).castSucc))

theorem appendClause_prior {n : Nat} (base : Circuit I n)
    (clause : Clause I) (x : I → F₂) (i : Fin n) :
    (appendClause base clause).run x (widen i (clauseDepth clause + 1)) = base.run x i := by
  induction clause with
  | nil =>
    change (base.append .zero).run x i.castSucc = _
    simp only [Circuit.run, Fin.snoc_castSucc]
  | cons literal rest ih =>
    simp only [appendClause, clauseDepth, Circuit.run, widen_succ, Fin.snoc_castSucc]
    simpa only [widen_succ] using ih

theorem appendClause_value {n : Nat} (base : Circuit I n) (clause : Clause I)
    (assignment : I → Bool) :
    (appendClause base clause).run (inputBits assignment) (Fin.last (n + clauseDepth clause)) =
      asBit (clause.eval assignment) := by
  induction clause with
  | nil =>
    change @Fin.snoc n (fun _ => F₂) (base.run (inputBits assignment)) 0 (Fin.last n) = 0
    rw [Fin.snoc_last]
  | cons literal rest ih =>
    simp only [appendClause, clauseDepth, Circuit.run, Fin.snoc_last, Fin.snoc_castSucc,
      Gate.value, wireValue, Sum.elim_inr, Clause.eval_cons]
    rw [ih]
    change @Fin.snoc (n + clauseDepth rest + 2) (fun _ => F₂) _ _
      (Fin.last (n + clauseDepth rest + 2)) = _
    rw [Fin.snoc_last]
    change bitOr (literalValue (asBit (assignment literal.1)) literal.2)
      (asBit (Clause.eval assignment rest)) = _
    rw [literal_asBit, bitOr_asBit]

theorem appendClause_rows {n : Nat} (base : Circuit I n) (clause : Clause I) :
    (appendClause base clause).rowCount = base.rowCount + (3 * clause.length + 1) := by
  induction clause with
  | nil => simp [appendClause, Circuit.rowCount, Gate.rowCount]
  | cons literal rest ih =>
    simp only [appendClause, Circuit.rowCount, Gate.rowCount, ih, List.length_cons, Nat.mul_succ]
    omega

def formulaDepth : CNF I → Nat
  | [] => 0
  | clause :: rest => ((formulaDepth rest + 1) + clauseDepth clause) + 1

def compile : (f : CNF I) → Circuit I (formulaDepth f + 1)
  | [] => .append .empty .one
  | clause :: rest =>
    let earlier := compile rest
    let withClause := appendClause earlier clause
    withClause.append (.andGate (.inr (Fin.last ((formulaDepth rest + 1) + clauseDepth clause)))
      (.inr (widen (Fin.last (formulaDepth rest)) (clauseDepth clause + 1))))

def output (f : CNF I) (x : I → F₂) : F₂ :=
  (compile f).run x (Fin.last (formulaDepth f))

theorem compiled_value (f : CNF I) (assignment : I → Bool) :
    output f (inputBits assignment) = asBit (f.eval assignment) := by
  induction f with
  | nil =>
    change @Fin.snoc 0 (fun _ => F₂) Fin.elim0 1 (Fin.last 0) = 1
    rw [Fin.snoc_last]
  | cons clause rest ih =>
    simp only [output, compile, formulaDepth, Circuit.run, Fin.snoc_last, Gate.value,
      wireValue, Sum.elim_inr, appendClause_value,
      appendClause_prior, CNF.eval_cons]
    change asBit (Clause.eval assignment clause) * output rest (inputBits assignment) = _
    rw [ih, mul_asBit]

theorem compile_rows (f : CNF I) :
    (compile f).rowCount = 1 + 3 * (f.vars.length + f.length) := by
  induction f with
  | nil => simp [compile, Circuit.rowCount, Gate.rowCount, CNF.vars]
  | cons clause rest ih =>
    simp only [compile, Circuit.rowCount, Gate.rowCount, appendClause_rows, ih, CNF.length_vars,
      List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem compile_width_three_rows (f : CNF I) (width : ∀ c ∈ f, c.length ≤ 3) :
    (compile f).rowCount ≤ 12 * f.length + 1 := by
  have occurrences := CNF.length_vars_le_mul_length width
  rw [compile_rows]
  omega

theorem guarded_projection_iff (f : CNF I) (assignment : I → Bool) :
    (∃ trace, (compile f).GuardedTrace (inputBits assignment) trace ∧
      trace (Fin.last (formulaDepth f)) = 1) ↔ f.eval assignment = true := by
  rw [(compile f).guarded_project_exact]
  change output f (inputBits assignment) = 1 ↔ _
  rw [compiled_value, asBit_eq_one]

theorem satisfiable_iff_guarded (f : CNF I) :
    f.Satisfiable ↔ ∃ (assignment : I → Bool) (trace : Fin (formulaDepth f + 1) → F₂),
      (compile f).GuardedTrace (inputBits assignment) trace ∧
        trace (Fin.last (formulaDepth f)) = 1 := by
  simp only [CNF.Satisfiable, guarded_projection_iff]

theorem output_always_zero_iff (f : CNF I) :
    (∀ x : I → F₂, output f x = 0) ↔ ¬ f.Satisfiable := by
  have representable : ∀ x : I → F₂, ∃ assignment, inputBits assignment = x := by
    intro x
    refine ⟨fun i => decide (x i = 1), ?_⟩
    funext i
    rcases bit_cases (x i) with h | h <;> simp [inputBits, asBit, h]
  constructor
  · rintro always ⟨assignment, satisfied⟩
    have impossible := always (inputBits assignment)
    rw [compiled_value, satisfied] at impossible
    exact one_ne_zero impossible
  · intro unsat x
    obtain ⟨assignment, rfl⟩ := representable x
    rw [compiled_value, asBit_eq_zero]
    cases h : f.eval assignment
    · rfl
    · exact (unsat ⟨assignment, h⟩).elim

end BooleanWitnessCircuitCNF

#print axioms BooleanWitnessCircuitCNF.compiled_value
#print axioms BooleanWitnessCircuitCNF.compile_rows
#print axioms BooleanWitnessCircuitCNF.compile_width_three_rows
#print axioms BooleanWitnessCircuitCNF.satisfiable_iff_guarded
#print axioms BooleanWitnessCircuitCNF.output_always_zero_iff
