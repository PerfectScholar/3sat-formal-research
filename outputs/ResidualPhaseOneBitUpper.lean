import ResidualPhaseOneBit

/-! One selector attains the matching bound using original cell literals. -/
namespace CanonicalResidual.PhaseProfileBudget

open Cslib.Logic.PL

def selectorSummary (n z : Nat) : CNF Nat :=
  ((List.finRange n).map fun i => [(z,true),(cell (0,i),false)]) ++
  (((List.finRange n).product (List.finRange n)).map
    fun (i,j) => [(z,false),(cell (1,i),false),(cell (2,j),false)])

theorem selector_count (n z : Nat) : (selectorSummary n z).length = n*n+n := by
  have size {A B : Type} (xs : List A) (ys : List B) :
      (xs.product ys).length = xs.length * ys.length := List.length_product xs ys
  simp [selectorSummary,size,Nat.add_comm]

theorem selector_width (n z : Nat) : ∀ r ∈ selectorSummary n z, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with first | second
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp first
    simp
  · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp second
    simp

theorem selector_literals (n : Nat) {l : Literal Nat} (seen : l ∈ (selectorSummary n 0).flatten) :
    l ∈ (family n).flatten ∧ l.1 ≠ 1 := by
  have a (i : Fin n) :
      [(0,true),(1,true),(cell (0,i),false)] ∈ family n :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_finRange i))))
  have b (i : Fin n) :
      [(0,true),(1,false),(cell (1,i),false)] ∈ family n :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_finRange i))))
  have c (i : Fin n) :
      [(0,false),(1,true),(cell (2,i),false)] ∈ family n :=
    List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_finRange i)))
  obtain ⟨r,hr,member⟩ := List.mem_flatten.mp seen
  rcases List.mem_append.mp hr with first | second
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨List.mem_flatten.mpr ⟨_,a i,by simp⟩,by decide⟩
    · exact ⟨List.mem_flatten.mpr ⟨_,a i,by simp⟩,(cell_away (0,i)).2⟩
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp second
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨List.mem_flatten.mpr ⟨_,List.mem_cons_self,by simp⟩,by decide⟩
    · exact ⟨List.mem_flatten.mpr ⟨_,b i,by simp⟩,(cell_away (1,i)).2⟩
    · exact ⟨List.mem_flatten.mpr ⟨_,c j,by simp⟩,(cell_away (2,j)).2⟩

private theorem paired_colors (n : Nat) (a : Nat → Bool) :
    (∀ i j : Fin n, a (cell (1,i)) = false ∨ a (cell (2,j)) = false) ↔
      ZeroColor n 1 a ∨ ZeroColor n 2 a := by
  classical
  constructor
  · intro rows
    by_cases first : ZeroColor n 1 a
    · exact .inl first
    · obtain ⟨i,hi⟩ := not_forall.mp first
      exact .inr fun j => (rows i j).resolve_left hi
  · rintro (left | right) i j
    · exact .inl (left i)
    · exact .inr (right j)

theorem selector_exact {n z : Nat} (away : ∀ i : Fin 3 × Fin n, cell i ≠ z) (a : Nat → Bool) :
    ExistsBit (selectorSummary n z) z a ↔ Relation n a := by
  have b₀ : (selectorSummary n z).eval (Function.update a z false) = true ↔ ZeroColor n 0 a := by
    simp [selectorSummary,CNF.eval_append,CNF.eval_map_eq_true_iff,Clause.eval_cons,
      Clause.eval_nil,Literal.eval,ZeroColor,Function.update_of_ne (away _)]
  have b₁ : (selectorSummary n z).eval (Function.update a z true) = true ↔
      ZeroColor n 1 a ∨ ZeroColor n 2 a := by
    rw [← paired_colors]
    simp [selectorSummary,CNF.eval_append,CNF.eval_map_eq_true_iff,Clause.eval_cons,
      Clause.eval_nil,Literal.eval,Function.update_of_ne (away _)]
  constructor
  · rintro ⟨x, hx⟩
    cases x
    · exact ⟨0,b₀.mp hx⟩
    · rcases b₁.mp hx with first | second
      · exact ⟨1,first⟩
      · exact ⟨2,second⟩
  · rintro ⟨c,good⟩
    fin_cases c
    · exact ⟨false,b₀.mpr good⟩
    · exact ⟨true,b₁.mpr (.inl good)⟩
    · exact ⟨true,b₁.mpr (.inr good)⟩

theorem optimum_oneBit {n : Nat} (two : 2 ≤ n) :
    (∀ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) →
      (∀ a, ExistsBit g 0 a ↔ (PairProjection.project (family n,(0,1))).eval a = true) →
      n*n+n ≤ g.length) ∧
    ∃ g : CNF Nat, g.length = n*n+n ∧ (∀ r ∈ g, r.length ≤ 3) ∧
      ∀ a, ExistsBit g 0 a ↔ (PairProjection.project (family n,(0,1))).eval a = true := by
  have away (i : Fin 3 × Fin n) : cell i ≠ 0 := (cell_away i).1
  exact ⟨fun g width eq => oneBit_count_lower two g away width
    (fun a => (eq a).trans (project_relation n a)),
    selectorSummary n 0,selector_count n 0,selector_width n 0,
    fun a => (selector_exact away a).trans (project_relation n a).symm⟩

theorem oneBit_budget_obstruction {n z : Nat} (three : 3 ≤ n) (g : CNF Nat)
    (away : ∀ i : Fin 3 × Fin n, cell i ≠ z) (wide : ∀ r ∈ g, r.length ≤ 3)
    (exactForm : ∀ a, ExistsBit g z a ↔ (PairProjection.project (family n,(0,1))).eval a = true) :
    (PairProjection.localRows (family n,(0,1))).length < g.length := by
  have need := oneBit_count_lower (show 2 ≤ n by omega) g away wide
    (fun a => (exactForm a).trans (project_relation n a))
  have bound := Nat.mul_le_mul_right n three
  rw [family_budget]
  omega

end CanonicalResidual.PhaseProfileBudget

#print axioms CanonicalResidual.PhaseProfileBudget.optimum_oneBit
#print axioms CanonicalResidual.PhaseProfileBudget.oneBit_budget_obstruction
