import BipartiteResidualRank

/-! The exact cut rank of pairwise disjoint positive two-literal clauses. -/

namespace PairedClauseCut

open AffinePivotDefect (F₂)
open LinearResidualOrder BipartiteResidualRank
open scoped BigOperators

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Labels (I : Type) := Bool × I

def bitOr (a b : F₂) : F₂ := if a = 1 then 1 else b

private theorem bitOr_comm (a b : F₂) : bitOr a b = bitOr b a := by
  rcases AffinePivotDefect.bit_cases a with h | h <;>
    rcases AffinePivotDefect.bit_cases b with k | k <;> simp [bitOr, h, k]

def pairs (x : Assign (Labels I)) : F₂ := ∏ i, bitOr (x (false, i)) (x (true, i))

def crosses (seen : Finset (Labels I)) : Finset I := Finset.univ.filter fun i =>
  ((false, i) ∈ seen ∧ (true, i) ∉ seen) ∨ ((false, i) ∉ seen ∧ (true, i) ∈ seen)

def leftPairs (seen : Finset (Labels I)) : Finset I :=
  Finset.univ.filter fun i => (false, i) ∈ seen ∧ (true, i) ∈ seen

def rightPairs (seen : Finset (Labels I)) : Finset I :=
  Finset.univ.filter fun i => (false, i) ∉ seen ∧ (true, i) ∉ seen

private def leftVar (seen : Finset (Labels I)) (i : I) : Labels I :=
  (if (false, i) ∈ seen then false else true, i)

private def rightVar (seen : Finset (Labels I)) (i : I) : Labels I :=
  (if (false, i) ∈ seen then true else false, i)

abbrev Crossing (seen : Finset (Labels I)) := ↥(crosses seen)

def leftCoord (seen : Finset (Labels I)) (x : Assign (Labels I)) : Crossing seen → F₂ :=
  fun i => x (leftVar seen i.val)

def suffix (seen : Finset (Labels I)) (y : Assign (Labels I)) : Crossing seen → F₂ :=
  fun i => y (rightVar seen i.val)

def leftClosed (seen : Finset (Labels I)) (x : Assign (Labels I)) : F₂ :=
  ∏ i ∈ leftPairs seen, bitOr (x (false, i)) (x (true, i))

def rightClosed (seen : Finset (Labels I)) (y : Assign (Labels I)) : F₂ :=
  ∏ i ∈ rightPairs seen, bitOr (y (false, i)) (y (true, i))

theorem singleton_table_or {A : Type} [Fintype A] [DecidableEq A] (x y : A → F₂) :
    table (fun i : A => ({i} : Finset A)) x y = ∏ i, bitOr (x i) (y i) := by
  simp only [table, zeros, BooleanSquarefree.term, Finset.prod_singleton, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  rcases AffinePivotDefect.bit_cases (x i) with h | h <;> simp [h, bitOr]

theorem factored (seen : Finset (Labels I)) (x y : Assign (Labels I)) :
    residual pairs seen x y =
      leftClosed seen x * table (fun i : Crossing seen => ({i} : Finset (Crossing seen)))
        (leftCoord seen x) (suffix seen y) * rightClosed seen y := by
  rw [singleton_table_or]
  have each (i : I) :
      bitOr (plug seen x y (false, i)) (plug seen x y (true, i)) =
        ((if i ∈ leftPairs seen then bitOr (x (false, i)) (x (true, i)) else 1) *
          (if i ∈ crosses seen then bitOr (x (leftVar seen i)) (y (rightVar seen i)) else 1)) *
          (if i ∈ rightPairs seen then bitOr (y (false, i)) (y (true, i)) else 1) := by
    by_cases lf : (false, i) ∈ seen <;> by_cases rt : (true, i) ∈ seen <;>
      simp [plug, lf, rt, crosses, leftPairs, rightPairs, leftVar, rightVar, bitOr_comm]
  change (∏ i, bitOr (plug seen x y (false, i)) (plug seen x y (true, i))) = _
  simp_rw [each]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  · congr 1
    · unfold leftClosed
      rw [← Finset.prod_filter]
      simp
    · rw [← Finset.prod_filter]
      have eq : (Finset.univ.filter fun i => i ∈ crosses seen) = crosses seen := by simp
      rw [eq, ← Finset.prod_attach]
      rfl
  · unfold rightClosed
    rw [← Finset.prod_filter]
    simp

private def place (seen : Finset (Labels I)) (side : I → Labels I) (x : Crossing seen → F₂)
    (v : Labels I) : F₂ :=
  if present : v.2 ∈ crosses seen then
    if v = side v.2 then x ⟨v.2, present⟩ else 1
  else 1

private theorem place_side (seen : Finset (Labels I)) (side : I → Labels I)
    (second : ∀ i, (side i).2 = i) (x : Crossing seen → F₂) (i : Crossing seen) :
    place seen side x (side i.val) = x i := by
  unfold place
  have inside : (side i.val).2 ∈ crosses seen := by rw [second]; exact i.property
  rw [dite_eq_left inside]
  have same : (side i.val) = side (side i.val).2 := by rw [second]
  rw [ite_eq_left same]
  congr 1
  exact Subtype.ext (second _)

private theorem left_lift (seen : Finset (Labels I)) (p : Crossing seen → F₂) :
    ∃ x, leftCoord seen x = p ∧ leftClosed seen x = 1 := by
  refine ⟨place seen (leftVar seen) p, ?_, ?_⟩
  · funext i
    exact place_side seen (leftVar seen) (fun _ => rfl) p i
  · apply Finset.prod_eq_one
    intro i member
    have both := (Finset.mem_filter.mp member).2
    have absent : i ∉ crosses seen := by simp [crosses, both.1, both.2]
    simp [place, absent, bitOr]

private theorem right_lift (seen : Finset (Labels I)) (q : Crossing seen → F₂) :
    ∃ y, suffix seen y = q ∧ rightClosed seen y = 1 := by
  refine ⟨place seen (rightVar seen) q, ?_, ?_⟩
  · funext i
    exact place_side seen (rightVar seen) (fun _ => rfl) q i
  · apply Finset.prod_eq_one
    intro i member
    have both := (Finset.mem_filter.mp member).2
    have absent : i ∉ crosses seen := by simp [crosses, both.1, both.2]
    simp [place, absent, bitOr]

theorem rank_at_cut (seen : Finset (Labels I)) :
    cutRank (residual pairs seen) = 2 ^ (crosses seen).card := by
  have same := cut_rank_factored
    (table (fun i : Crossing seen => ({i} : Finset (Crossing seen)))) (residual pairs seen)
    (leftCoord seen) (suffix seen) (leftClosed seen) (rightClosed seen)
    (factored seen) (left_lift seen) (right_lift seen)
  rw [same, matching_rank, Fintype.card_coe]

end
end PairedClauseCut

#print axioms PairedClauseCut.rank_at_cut
