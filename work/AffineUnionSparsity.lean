import AffineUnionVolume
import Mathlib.Data.Finset.Max

/-! An order with few earlier intersecting neighbors bounds the number of
    distinct nonempty affine intersections that can contribute to volume. -/

namespace AffineUnionSparsity

open AffineUnionVolume
open scoped BigOperators

variable {α : Type} [DecidableEq α]

private theorem generated_from_selection (pieces : List (Finset α)) (t : Finset α)
    (inside : t ∈ generated pieces) :
    ∃ selection : List (Finset α), selection ≠ [] ∧
      (∀ p ∈ selection, p ∈ pieces) ∧ ∀ x, x ∈ t ↔ ∀ p ∈ selection, x ∈ p := by
  induction pieces generalizing t with
  | nil => simp [generated] at inside
  | cons p tail prior =>
      change t ∈ insert p (generated tail ∪ (generated tail).image (p ∩ ·)) at inside
      rcases Finset.mem_insert.mp inside with equal | others
      · subst t
        exact ⟨[p], by simp, by simp, by simp⟩
      rcases Finset.mem_union.mp others with old | newIntersection
      · obtain ⟨sel, ne, contained, exact⟩ := prior _ old
        exact ⟨sel, ne, fun q hq => List.mem_cons_of_mem _ (contained q hq), exact⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp newIntersection
        obtain ⟨sel, _, contained, exact⟩ := prior _ hu
        refine ⟨p :: sel, by simp, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (contained q hq)
        · intro x
          rw [Finset.mem_inter, exact]
          constructor
          · rintro ⟨onP, others⟩ q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact onP
            · exact others q hq
          · intro all
            exact ⟨all p List.mem_cons_self, fun q hq => all q (List.mem_cons_of_mem _ hq)⟩

variable [Fintype α] {m : ℕ}

def intersection (pieces : Fin m → Finset α) (indices : Finset (Fin m)) : Finset α :=
  Finset.univ.filter (fun x => ∀ i ∈ indices, x ∈ pieces i)

def eligible (pieces : Fin m → Finset α) : Finset (Finset (Fin m)) :=
  Finset.univ.powerset.filter (fun indices => indices.Nonempty ∧ (intersection pieces indices).Nonempty)

def earlierNeighbors (pieces : Fin m → Finset α) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => j < i ∧ (pieces i ∩ pieces j).Nonempty)

/-- A common point forces all earlier terms in a selection to be neighbors
    of its largest index. -/
theorem eligible_card_le (pieces : Fin m → Finset α) (d : ℕ)
    (bounded : ∀ i, (earlierNeighbors pieces i).card ≤ d) :
    (eligible pieces).card ≤ m * 2 ^ d := by
  let candidates := fun i => (earlierNeighbors pieces i).powerset.image (insert i ·)
  have included : eligible pieces ⊆ Finset.univ.biUnion candidates := by
    intro I hI
    have pair := (Finset.mem_filter.mp hI).2
    let i := I.max' pair.1
    have hi : i ∈ I := Finset.max'_mem _ _
    obtain ⟨x, hx⟩ := pair.2
    have hits := (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨I.erase i, Finset.mem_powerset.mpr ?_,
      Finset.insert_erase hi⟩
    intro j hj
    have before : j < i := Finset.lt_max'_of_mem_erase_max' I pair.1 hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, before,
      ⟨x, Finset.mem_inter.mpr ⟨hits i hi, hits j (Finset.mem_of_mem_erase hj)⟩⟩⟩
  calc
    (eligible pieces).card ≤ (Finset.univ.biUnion candidates).card := Finset.card_le_card included
    _ ≤ ∑ i, (candidates i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin m, 2 ^ d := Finset.sum_le_sum (fun i _ => by
      dsimp [candidates]
      apply Finset.card_image_le.trans
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) (bounded i))
    _ = m * 2 ^ d := by simp

theorem nonempty_intersections_le (pieces : Fin m → Finset α) (d : ℕ)
    (bounded : ∀ i, (earlierNeighbors pieces i).card ≤ d) :
    ((generated (List.ofFn pieces)).filter Finset.Nonempty).card ≤ m * 2 ^ d := by
  have included : (generated (List.ofFn pieces)).filter Finset.Nonempty ⊆
      (eligible pieces).image (intersection pieces) := by
    intro t ht
    obtain ⟨generatedT, nonemptyT⟩ := Finset.mem_filter.mp ht
    obtain ⟨selection, ne, appears, exact⟩ := generated_from_selection _ t generatedT
    let I : Finset (Fin m) := Finset.univ.filter (fun i => pieces i ∈ selection)
    have inSelection (p : Finset α) (hp : p ∈ selection) :
        ∃ i ∈ I, pieces i = p := by
      obtain ⟨i, eq⟩ := List.mem_ofFn.mp (appears p hp)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.symm ▸ hp⟩, eq⟩
    have notEmpty : I.Nonempty := by
      cases selection with
      | nil => exact False.elim (ne rfl)
      | cons p rest =>
          obtain ⟨i, hi, _⟩ := inSelection p List.mem_cons_self
          exact ⟨i, hi⟩
    have same : intersection pieces I = t := by
      ext x
      rw [exact]
      constructor
      · intro inter p hp
        obtain ⟨i, hi, rfl⟩ := inSelection p hp
        exact (Finset.mem_filter.mp inter).2 i hi
      · intro hits
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi =>
          hits _ (Finset.mem_filter.mp hi).2⟩
    refine Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.subset_univ _), notEmpty, ?_⟩, same⟩
    rwa [same]
  exact (Finset.card_le_card included).trans
    (Finset.card_image_le.trans (eligible_card_le pieces d bounded))

theorem nonzero_keys_le (pieces : Fin m → Finset α) (d : ℕ)
    (bounded : ∀ i, (earlierNeighbors pieces i).card ≤ d) :
    (((collect (List.ofFn pieces)).support).filter Finset.Nonempty).card ≤ m * 2 ^ d := by
  apply (Finset.card_le_card ?_).trans (nonempty_intersections_le pieces d bounded)
  intro x hx
  have h := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨support_subset_generated _ h.1, h.2⟩

end AffineUnionSparsity

#print axioms AffineUnionSparsity.eligible_card_le
#print axioms AffineUnionSparsity.nonempty_intersections_le
#print axioms AffineUnionSparsity.nonzero_keys_le
