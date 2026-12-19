import ResidualAffineScopedImageNative

/-! Two prescribed bits leave a free selector in every parity block. -/
namespace CanonicalResidual.AffineScopedImage

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffinePropagationBarrier (selector row row_eval admissible)

private def spareIndex (i x y : Nat) : Nat :=
  if selector i 0 ≠ x ∧ selector i 0 ≠ y then 0
  else if selector i 1 ≠ x ∧ selector i 1 ≠ y then 1
  else 2

private theorem spareIndex_spec (i x y : Nat) :
    spareIndex i x y ≤ 2 ∧ selector i (spareIndex i x y) ≠ x ∧ selector i (spareIndex i x y) ≠ y := by
  unfold spareIndex
  split
  · exact ⟨by decide,‹_ ∧ _›⟩
  · rename_i h₀
    split
    · exact ⟨by decide,‹_ ∧ _›⟩
    · rename_i h₁
      have forced (v : Nat) (no : ¬ (v ≠ x ∧ v ≠ y)) : v = x ∨ v = y := by
        by_cases hx : v = x
        · exact Or.inl hx
        · right
          by_contra hy
          exact no ⟨hx,hy⟩
      refine ⟨le_rfl,?_,?_⟩ <;> intro used <;>
        rcases forced _ h₀ with left | left <;> rcases forced _ h₁ with right | right <;>
        unfold selector at used left right <;> omega

private def repair (a : Nat → Bool) (x y : Nat) (v : Nat) : Bool :=
  let i := v/4
  if v = selector i (spareIndex i x y) then
    a v ^^ (true ^^ ((a (selector i 0) ^^ a (selector i 1)) ^^ a (selector i 2)))
  else a v

private theorem repair_left (a : Nat → Bool) (x y : Nat) : repair a x y x = a x := by
  have h := (spareIndex_spec (x/4) x y).2.1
  exact ite_eq_right (Ne.symm h)

private theorem repair_right (a : Nat → Bool) (x y : Nat) : repair a x y y = a y := by
  have h := (spareIndex_spec (y/4) x y).2.2
  exact ite_eq_right (Ne.symm h)

private theorem repair_at (a : Nat → Bool) (x y i k : Nat) (cap : k ≤ 2) :
    repair a x y (selector i k) =
      if k = spareIndex i x y then
        a (selector i k) ^^ (true ^^ ((a (selector i 0) ^^ a (selector i 1)) ^^ a (selector i 2)))
      else a (selector i k) := by
  have index : selector i k / 4 = i := by unfold selector; omega
  have slot : selector i k = selector i (spareIndex i x y) ↔ k = spareIndex i x y := by
    unfold selector
    omega
  simp only [repair,index,slot]

private theorem repair_row (a : Nat → Bool) (x y i : Nat) : (row i).Holds (repair a x y) := by
  apply (row_eval _ _).mpr
  rw [repair_at _ _ _ _ 0 (by decide),repair_at _ _ _ _ 1 (by decide),repair_at _ _ _ _ 2 (by decide)]
  have cap := (spareIndex_spec i x y).1
  have which : spareIndex i x y = 0 ∨ spareIndex i x y = 1 ∨ spareIndex i x y = 2 := by omega
  generalize a (selector i 0) = u
  generalize a (selector i 1) = v
  generalize a (selector i 2) = w
  rcases which with pos | pos | pos <;> rw [pos] <;> cases u <;> cases v <;> cases w <;> rfl

private def seed (x y : Nat) (u v : Bool) (i : Nat) : Bool :=
  if i = x then u else if i = y then v else false

theorem selector_board_full_pairs (f : CNF Nat) {x y : Nat} (apart : x ≠ y) (u v : Bool) :
    ∃ a, (PhaseJoin.AffinePropagationBarrier.encode f).1.Holds a ∧ a x = u ∧ a y = v := by
  let a := seed x y u v
  refine ⟨repair a x y,?_,?_,?_⟩
  · intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact repair_row _ _ _ _
  · rw [repair_left]; simp [a,seed]
  · rw [repair_right]; simp [a,seed,Ne.symm apart]

theorem image_board_full_pairs (f : CNF Nat) {x y : Nat} (apart : x ≠ y) (u v : Bool) :
    ∃ a, (image f).2.1.Holds a ∧ a x = u ∧ a y = v := by
  by_cases h : admissible f = true
  · obtain ⟨a,model,left,right⟩ := selector_board_full_pairs f apart u v
    refine ⟨a,?_,left,right⟩
    rw [image_layout,ite_eq_left h]
    apply (repeated_holds _ _).mpr
    rwa [gates_equations]
  · refine ⟨seed x y u v,?_,by simp [seed],by simp [seed,Ne.symm apart]⟩
    rw [image_layout,ite_eq_right h]
    intro e he
    exact (List.not_mem_nil he).elim

theorem source_report_quiet (f : CNF Nat) :
    ComponentCutAffineQuotient.report (source f) = (true,[]) := by
  have model := (AffineScopedShortening.prepare_live (source f)).mp (image_live f)
  refine Prod.ext ((ComponentCutAffineQuotient.report_live _).mpr model) ?_
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨x,y,b⟩ used
  have consequence := ((ComponentCutAffineQuotient.report_iff _ _).mp used).2
  have opposite : (!b) ≠ b := by cases b <;> decide
  by_cases apart : x = y
  · subst y
    obtain ⟨a,ha,left,_⟩ := image_board_full_pairs f (show x ≠ x+1 by omega) (!b) false
    have implication := consequence a ha
    have equal : a x = b := by
      simpa [ComponentCutAffineQuotient.equation,AffineEquation.Holds] using implication
    exact opposite (left.symm.trans equal)
  · obtain ⟨a,ha,left,right⟩ := image_board_full_pairs f apart false (!b)
    have implication := consequence a ha
    have equal : a x + a y = b := by
      simpa [ComponentCutAffineQuotient.equation,AffineEquation.Holds,apart] using implication
    rw [left,right] at equal
    exact opposite (by simpa only [show (false : Bool) = 0 from rfl,zero_add] using equal)

end CanonicalResidual.AffineScopedImage
