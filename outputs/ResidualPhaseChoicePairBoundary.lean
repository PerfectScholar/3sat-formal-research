import ResidualPhaseChoicePair

namespace CanonicalResidual.ProjectionWidth.ChoicePair

open Cslib.Logic.PL

/-- Choice i forces its own neighbor to take the value true. -/
def supportsThree (values : Fin 3 → Bool) : Prop :=
  ∃ i : Fin 3, ∀ j : Fin 3, i = j → values j = true

theorem supportsThree_iff (values : Fin 3 → Bool) :
    supportsThree values ↔ ∃ i : Fin 3, values i = true := by
  exact ⟨fun ⟨i,h⟩ => ⟨i,h i rfl⟩,fun ⟨i,h⟩ => ⟨i,fun j eq => eq ▸ h⟩⟩

def unaryBinary (one : Fin 3 → Bool → Prop)
    (two : Fin 3 → Fin 3 → Bool → Bool → Prop) (values : Fin 3 → Bool) : Prop :=
  (∀ i, one i (values i)) ∧ ∀ i j, two i j (values i) (values j)

/-- No conjunction of unary and binary tests over the same three options
    can encode the projected relation of this degree-three elimination. -/
theorem degree_three_needs_joint_relation (one : Fin 3 → Bool → Prop)
    (two : Fin 3 → Fin 3 → Bool → Bool → Prop) :
    ¬ ∀ values, supportsThree values ↔ unaryBinary one two values := by
  intro exact_
  have spare (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  have small (i j : Fin 3) : one i false ∧ two i j false false := by
    obtain ⟨k,ki,kj⟩ := spare i j
    let world (u : Fin 3) := u == k
    have yes : supportsThree world := (supportsThree_iff _).mpr ⟨k,by simp [world]⟩
    have inputI : world i = false := by simp [world,Ne.symm ki]
    have inputJ : world j = false := by simp [world,Ne.symm kj]
    have fits := (exact_ world).mp yes
    exact ⟨by simpa only [inputI] using fits.1 i,by simpa only [inputI,inputJ] using fits.2 i j⟩
  have allFalse : unaryBinary one two (fun _ => false) :=
    ⟨fun i => (small i i).1,fun i j => (small i j).2⟩
  obtain ⟨i,no⟩ := (supportsThree_iff _).mp ((exact_ _).mpr allFalse)
  exact Bool.false_ne_true no

def ternaryGate : CNF Nat :=
  [[(3,false),(0,true)],[(4,false),(1,true)],[(5,false),(2,true)],[(3,true),(4,true),(5,true)]]

/-- The obstruction arises when projecting three Boolean names from a 3-CNF:
    each auxiliary option can be true only if its own boundary name is true. -/
theorem gate_projects_supportsThree (values : Fin 3 → Bool) :
    (∃ a : Nat → Bool, ternaryGate.eval a = true ∧ ∀ i : Fin 3, a i.val = values i) ↔
      supportsThree values := by
  rw [supportsThree_iff]
  constructor
  · rintro ⟨a,model,agrees⟩
    have read := (CNF.eval_eq_true_iff ..).mp model
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp
      (read [(3,true),(4,true),(5,true)] (by simp [ternaryGate]))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · refine ⟨0,?_⟩
      have h := read [(3,false),(0,true)] (by simp [ternaryGate])
      change a 3 = true at yes
      rw [← agrees 0]
      simpa [Clause.eval_cons,Literal.eval,yes] using h
    · refine ⟨1,?_⟩
      have h := read [(4,false),(1,true)] (by simp [ternaryGate])
      change a 4 = true at yes
      rw [← agrees 1]
      simpa [Clause.eval_cons,Literal.eval,yes] using h
    · refine ⟨2,?_⟩
      have h := read [(5,false),(2,true)] (by simp [ternaryGate])
      change a 5 = true at yes
      rw [← agrees 2]
      simpa [Clause.eval_cons,Literal.eval,yes] using h
  · rintro ⟨i,hi⟩
    let a (n : Nat) := if h : n < 3 then values ⟨n,h⟩ else n == i.val+3
    have agrees (j : Fin 3) : a j.val = values j := by simp [a,j.isLt]
    refine ⟨a,?_,agrees⟩
    fin_cases i <;>
      simpa [ternaryGate,a,CNF.eval_cons,Clause.eval_cons,Literal.eval] using hi

end CanonicalResidual.ProjectionWidth.ChoicePair

#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.degree_three_needs_joint_relation
#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.gate_projects_supportsThree
