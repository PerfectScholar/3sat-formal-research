import ResidualSemanticMinorityGuards

/-! Check semantic equality with a countermodel query for each clause, in both directions. -/
namespace CanonicalResidual.SemanticMinorityGuards

open Cslib.Logic.PL Cslib.Complexity
open SharedMinorityTail (Assignment eraseName)

abbrev ProfilePair := CNF Nat × CNF Nat
abbrev Denial := CNF Nat × Clause Nat

def deny (q : Denial) : CNF Nat := (q.2.map fun l => [flip l]) ++ q.1

private theorem unit_eval {a : Assignment} {l : Pivot} :
    Clause.eval a [flip l] = true ↔ a l.1 ≠ l.2 := by
  simp only [Clause.eval_eq_true_iff,List.mem_singleton,exists_eq_left,flip]
  cases h : a l.1 <;> cases k : l.2 <;> simp_all

theorem deny_eval (q : Denial) (a : Assignment) :
    (deny q).eval a = true ↔ q.1.eval a = true ∧ q.2.eval a = false := by
  rw [deny,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨units,base⟩
    refine ⟨base,Bool.eq_false_iff.mpr ?_⟩
    rintro row
    obtain ⟨l,seen,holds⟩ := (Clause.eval_eq_true_iff ..).mp row
    exact unit_eval.mp ((CNF.eval_eq_true_iff ..).mp units _ (List.mem_map_of_mem seen)) holds
  · rintro ⟨base,row⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,base⟩
    intro c seen
    obtain ⟨l,inRow,rfl⟩ := List.mem_map.mp seen
    apply unit_eval.mpr
    intro holds
    have yes := (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,holds⟩
    simp [row] at yes

def binary (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 2))

theorem binary_exact (f : CNF Nat) : binary f = true ↔ ∀ r ∈ f, r.length ≤ 2 := by
  simp only [binary,List.all_eq_true,decide_eq_true_eq]

def entails (q : ProfilePair) : Bool := q.2.all (fun r => !(TwoSAT.solve (deny (q.1,r))))

theorem entails_exact {q : ProfilePair} (width : binary q.1 = true) :
    entails q = true ↔ ∀ a : Assignment, q.1.eval a = true → q.2.eval a = true := by
  have queryWidth (r : Clause Nat) : ∀ c ∈ deny (q.1,r), c.length ≤ 2 := by
    intro c seen
    rcases List.mem_append.mp seen with h | h
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
      simp
    · exact (binary_exact _).mp width c h
  simp only [entails,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
  constructor
  · intro checks a base
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    by_contra wrong
    have yes := (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr
      ⟨queryWidth r,a,(deny_eval (q.1,r) a).mpr ⟨base,Bool.eq_false_iff.mpr wrong⟩⟩)
    exact checks r used yes
  · intro implication r used canRefute
    obtain ⟨_,a,h⟩ := mem_TwoSAT.mp ((TwoSAT.solve_eq_true_iff_mem _).mp canRefute)
    obtain ⟨base,counter⟩ := (deny_eval (q.1,r) a).mp h
    have yes := (CNF.eval_eq_true_iff ..).mp (implication a base) r used
    simp [counter] at yes

def equivalent (q : ProfilePair) : Bool := ((binary q.1 && binary q.2) && entails q) && entails (q.2,q.1)

theorem equivalent_exact (q : ProfilePair) : equivalent q = true ↔
    binary q.1 = true ∧ binary q.2 = true ∧ ∀ a : Assignment, q.1.eval a = q.2.eval a := by
  simp only [equivalent,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨left,right⟩,toRight⟩,toLeft⟩
    exact ⟨left,right,fun a => Bool.eq_iff_iff.mpr
      ⟨(entails_exact left).mp toRight a,(entails_exact (q := (q.2,q.1)) right).mp toLeft a⟩⟩
  · rintro ⟨left,right,same⟩
    exact ⟨⟨⟨left,right⟩,(entails_exact left).mpr (fun a h => (same a) ▸ h)⟩,
      (entails_exact (q := (q.2,q.1)) right).mpr (fun a h => (same a).symm ▸ h)⟩

abbrev Pair := Pivot × Pivot
abbrev Query := CNF Nat × Pair

def sideCheck (q : Query) : Bool := q.1.all fun r => !(minority q.2.1 r) ||
  (!(r.contains q.2.1) && !(r.any fun l => l.1 == q.2.2.1))

theorem sideCheck_sound {q : Query} (ok : sideCheck q = true) : Proper q.1 q.2.1 q.2.2 := by
  have rows := List.all_eq_true.mp ok
  have parts (r : Clause Nat) (used : r ∈ q.1) (negative : minority q.2.1 r = true) :
      q.2.1 ∉ r ∧ ∀ l ∈ r, l.1 ≠ q.2.2.1 := by
    simpa [negative,Bool.not_eq_true',ne_eq,List.any_eq_true,List.contains_iff_mem] using rows r used
  exact ⟨fun r used neg => (parts r used neg).1,
    fun r used neg l hl => (parts r used neg).2 l (List.mem_filter.mp hl).1⟩

theorem sideCheck_complete {q : Query} (different : q.2.1.1 ≠ q.2.2.1)
    (proper : Proper q.1 q.2.1 q.2.2) : sideCheck q = true := by
  apply List.all_eq_true.mpr
  intro r used
  cases negative : minority q.2.1 r
  · simp
  · have outside (l : Pivot) (seen : l ∈ r) : l.1 ≠ q.2.2.1 := by
      intro name
      have other : l.1 ≠ q.2.1.1 := fun bad => different (bad.symm.trans name)
      have tail : l ∈ eraseName q.2.1.1 r := List.mem_filter.mpr ⟨seen,by simp [other]⟩
      exact proper.external r used negative l tail name
    have noOther : (r.any fun l => l.1 == q.2.2.1) = false := Bool.eq_false_iff.mpr (by
      intro hit
      obtain ⟨l,seen,eq⟩ := List.any_eq_true.mp hit
      exact outside l seen (beq_iff_eq.mp eq))
    simpa [noOther] using proper.noMajority r used negative

def admissible (q : Query) : Bool :=
  ((q.2.1.1 != q.2.2.1 && sideCheck q) && sideCheck (q.1,q.2.2,q.2.1)) &&
    equivalent (profile q.1 q.2.1,profile q.1 q.2.2)

theorem admissible_sound {q : Query} (ok : admissible q = true) : EquivalentPair q.1 q.2.1 q.2.2 := by
  simp only [admissible,Bool.and_eq_true,bne_iff_ne] at ok
  exact ⟨ok.1.1.1,sideCheck_sound ok.1.1.2,sideCheck_sound (q := (q.1,q.2.2,q.2.1)) ok.1.2,
    ((equivalent_exact _).mp ok.2).2.2⟩

theorem admissible_iff_of_width3 {q : Query} (width : ∀ r ∈ q.1, r.length ≤ 3) :
    admissible q = true ↔ EquivalentPair q.1 q.2.1 q.2.2 := by
  refine ⟨admissible_sound,fun valid => ?_⟩
  have guardsEq := (equivalent_exact (profile q.1 q.2.1,profile q.1 q.2.2)).mpr
    ⟨(binary_exact _).mpr (profile_width width),(binary_exact _).mpr (profile_width width),valid.same⟩
  simp only [admissible,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨valid.different,sideCheck_complete valid.different valid.left⟩,
    sideCheck_complete (q := (q.1,q.2.2,q.2.1)) valid.different.symm valid.right⟩,guardsEq⟩

/-! Independent positive unit demands characterize when the two signals can always be identified. -/

def permits (d g s : Bool) : Prop := (d = true → s = true) ∧ (s = true → g = true)

theorem equal_iff_uniform {g h : Bool} : g = h ↔ ∀ x y : Bool,
    (∃ v w : Bool, permits x g v ∧ permits y h w) ↔ (∃ s : Bool, permits x g s ∧ permits y h s) := by
  unfold permits
  cases g <;> cases h <;> decide

end CanonicalResidual.SemanticMinorityGuards

#print axioms CanonicalResidual.SemanticMinorityGuards.equivalent_exact
#print axioms CanonicalResidual.SemanticMinorityGuards.admissible_sound
#print axioms CanonicalResidual.SemanticMinorityGuards.admissible_iff_of_width3
#print axioms CanonicalResidual.SemanticMinorityGuards.equal_iff_uniform
