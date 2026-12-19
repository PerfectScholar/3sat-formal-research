import ResidualBoundedPivot

namespace CanonicalResidual.WidthThreeProjection.Fan

open Cslib.Logic.PL

abbrev Var (n : Nat) := Option (Fin n ⊕ Fin n)

def left (i : Fin n) : Var n := some (.inl i)
def right (j : Fin n) : Var n := some (.inr j)

def relation (a : Var n → Bool) : Prop :=
  a none = true ∨ (∀ i, a (left i) = true) ∨ (∀ j, a (right j) = true)

def source (n : Nat) : CNF (Option (Var n)) :=
  ((List.finRange n).map fun i => [(none,true),(some none,true),(some (left i),true)]) ++
  ((List.finRange n).map fun j => [(none,false),(some none,true),(some (right j),true)])

theorem source_rows (n : Nat) : (source n).length = 2*n := by simp [source]; omega

def withPivot (a : Var n → Bool) (b : Bool) : Option (Var n) → Bool := fun v => v.elim b a

theorem source_projection (a : Var n → Bool) :
    (∃ b : Bool, (source n).eval (withPivot a b) = true) ↔ relation a := by
  rw [relation]
  cases h : a none with
  | true =>
    refine ⟨fun _ => Or.inl rfl,fun _ => ⟨false,?_⟩⟩
    simp [source,CNF.eval_append,CNF.eval_map_eq_true_iff,Clause.eval_cons,Literal.eval,withPivot,h]
  | false =>
    simp only [Bool.false_eq_true,false_or]
    constructor
    · rintro ⟨b,good⟩
      cases b
      · left
        simpa [source,CNF.eval_append,CNF.eval_map_eq_true_iff,Clause.eval_cons,Literal.eval,withPivot,h] using good
      · right
        simpa [source,CNF.eval_append,CNF.eval_map_eq_true_iff,Clause.eval_cons,Literal.eval,withPivot,h] using good
    · rintro (aLeft | aRight)
      · exact ⟨false,by simp [source,CNF.eval_append,CNF.eval_map_eq_true_iff,Clause.eval_cons,Literal.eval,withPivot,h,aLeft]⟩
      · exact ⟨true,by simp [source,CNF.eval_append,CNF.eval_map_eq_true_iff,Clause.eval_cons,Literal.eval,withPivot,h,aRight]⟩

private def hole (i j : Fin n) : Var n → Bool
  | none => false
  | some (.inl k) => decide (k ≠ i)
  | some (.inr k) => decide (k ≠ j)

private theorem hole_fails (i j : Fin n) : ¬ relation (hole i j) := by
  rintro (shared | first | second)
  · contradiction
  · simpa [hole,left] using first i
  · simpa [hole,right] using second j

private theorem fix_left (i j : Fin n) : relation (Function.update (hole i j) (left i) true) := by
  apply Or.inr ∘ Or.inl
  intro k
  by_cases e : k = i
  · simp [e]
  · simp [hole,left,e]

private theorem fix_right (i j : Fin n) : relation (Function.update (hole i j) (right j) true) := by
  apply Or.inr ∘ Or.inr
  intro k
  by_cases e : k = j
  · simp [e]
  · simp [hole,right,e]

private theorem new_positive {V : Type} [DecidableEq V] {r : Clause V} {a : V → Bool} {v : V}
    (bad : r.eval a ≠ true) (good : r.eval (Function.update a v true) = true) : (v,true) ∈ r := by
  obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp good
  have same : l.1 = v := by
    by_contra away
    exact bad ((Clause.eval_eq_true_iff ..).mpr
      ⟨l,hl,by simpa only [Literal.eval,Function.update_of_ne away] using truth⟩)
  have sign : l.2 = true := by simpa [same] using truth.symm
  have pair : l = (v,true) := Prod.ext same sign
  exact pair ▸ hl

theorem mandatory_row {g : CNF (Var n)} (exactForm : ∀ a, g.eval a = true ↔ relation a)
    (i j : Fin n) : ∃ r ∈ g, r.eval (hole i j) ≠ true ∧
      (none,true) ∈ r ∧ (left i,true) ∈ r ∧ (right j,true) ∈ r := by
  classical
  have bad : g.eval (hole i j) ≠ true := fun yes => hole_fails i j ((exactForm _).mp yes)
  have fails : ∃ r ∈ g, r.eval (hole i j) ≠ true := by
    by_contra no
    apply bad
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    by_contra rowBad
    exact no ⟨r,hr,rowBad⟩
  obtain ⟨r,hr,rowBad⟩ := fails
  have shared : relation (Function.update (hole i j) none true) := Or.inl (by simp)
  have supplies {v : Var n} (yes : relation (Function.update (hole i j) v true)) : (v,true) ∈ r :=
    new_positive rowBad ((CNF.eval_eq_true_iff ..).mp ((exactForm _).mpr yes) _ hr)
  exact ⟨r,hr,rowBad,supplies shared,supplies (fix_left i j),supplies (fix_right i j)⟩

theorem exact_projection_quadratic {g : CNF (Var n)} (exactForm : ∀ a, g.eval a = true ↔ relation a) :
    n^2 ≤ g.length := by
  classical
  let find (p : Fin n × Fin n) := Classical.choose (mandatory_row exactForm p.1 p.2)
  have facts (p : Fin n × Fin n) := Classical.choose_spec (mandatory_row exactForm p.1 p.2)
  let index (p : Fin n × Fin n) : ↑g.toFinset := ⟨find p,List.mem_toFinset.mpr (facts p).1⟩
  have unique : Function.Injective index := by
    intro p q same
    have sameRow : find p = find q := congrArg Subtype.val same
    have falseRow : (find p).eval (hole q.1 q.2) ≠ true := sameRow.symm ▸ (facts q).2.1
    apply Prod.ext
    · by_contra ne
      exact falseRow ((Clause.eval_eq_true_iff ..).mpr
        ⟨(left p.1,true),(facts p).2.2.2.1,by simp [hole,left,ne]⟩)
    · by_contra ne
      exact falseRow ((Clause.eval_eq_true_iff ..).mpr
        ⟨(right p.2,true),(facts p).2.2.2.2,by simp [hole,right,ne]⟩)
  have count := Fintype.card_le_of_injective index unique
  have bound : n^2 ≤ g.toFinset.card := by
    simpa only [pow_two,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using count
  exact bound.trans (List.toFinset_card_le _)

theorem fan_projection_lower {g : CNF (Var n)}
    (rep : ∀ a, g.eval a = true ↔ ∃ b : Bool, (source n).eval (withPivot a b) = true) : n^2 ≤ g.length :=
  exact_projection_quadratic (fun a => (rep a).trans (source_projection a))

end CanonicalResidual.WidthThreeProjection.Fan

#print axioms CanonicalResidual.WidthThreeProjection.Fan.fan_projection_lower
