import ResidualSharedImplication

/-! A profitable complete implication block has a bounded-size witness. -/
namespace CanonicalResidual.ImplicationDiscovery

open SharedImplication

private theorem saving_dimensions {m n : Nat} (gain : m+n < m*n) :
    (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ 2 ≤ n) := by
  have left : 2 ≤ m := by
    by_contra! small
    have ends : m = 0 ∨ m = 1 := by omega
    rcases ends with rfl | rfl <;> simp at gain
  have right : 2 ≤ n := by
    by_contra! small
    have ends : n = 0 ∨ n = 1 := by omega
    rcases ends with rfl | rfl <;> simp at gain
  by_cases wide : 3 ≤ m
  · exact .inr ⟨wide,right⟩
  by_cases tall : 3 ≤ n
  · exact .inl ⟨left,tall⟩
  have ml : m = 2 := by omega
  have nr : n = 2 := by omega
  simp [ml,nr] at gain

/-- A profitable complete block always contains a six-edge profitable block. -/
theorem profitable_has_small_block (es : Edges) (xs ys : List Nat)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (included : ∀ x ∈ xs, ∀ y ∈ ys, (x,y) ∈ es)
    (gain : xs.length + ys.length < xs.length * ys.length) :
    ∃ l r : List Nat, l.Nodup ∧ r.Nodup ∧
      ((l.length = 2 ∧ r.length = 3) ∨ (l.length = 3 ∧ r.length = 2)) ∧
      ∀ x ∈ l, ∀ y ∈ r, (x,y) ∈ es := by
  have build (m n : Nat) (left : m ≤ xs.length) (right : n ≤ ys.length)
      (shape : (m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2)) :
      ∃ l r : List Nat, l.Nodup ∧ r.Nodup ∧
        ((l.length = 2 ∧ r.length = 3) ∨ (l.length = 3 ∧ r.length = 2)) ∧
        ∀ x ∈ l, ∀ y ∈ r, (x,y) ∈ es := by
    have subL : (xs.take m).Sublist xs := List.take_sublist _ _
    have subR : (ys.take n).Sublist ys := List.take_sublist _ _
    refine ⟨xs.take m,ys.take n,subL.nodup nx,subR.nodup ny,?_,?_⟩
    · simpa only [List.length_take,Nat.min_eq_left left,Nat.min_eq_left right] using shape
    · exact fun x hx y hy => included x (subL.subset hx) y (subR.subset hy)
  rcases saving_dimensions gain with ⟨left,right⟩ | ⟨left,right⟩
  · exact build 2 3 left right (Or.inl ⟨rfl,rfl⟩)
  · exact build 3 2 left right (Or.inr ⟨rfl,rfl⟩)

end CanonicalResidual.ImplicationDiscovery

#print axioms CanonicalResidual.ImplicationDiscovery.profitable_has_small_block
