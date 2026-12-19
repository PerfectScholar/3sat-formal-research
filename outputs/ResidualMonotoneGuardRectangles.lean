import ResidualMonotoneGuardHalves

namespace CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

open scoped Finset

variable {aux : Finset Nat} {blocks : Bool → Finset Nat} {C : Choices Bool aux}

theorem phase_bound_of_fixed (phases : Finset (Phase aux)) (fixed : Finset ↥aux)
    (same : ∀ p ∈ phases, ∀ q ∈ phases, ∀ x ∈ fixed, p x = q x) :
    phases.card ≤ 2 ^ (aux.card - fixed.card) := by
  classical
  let free := (Finset.univ : Finset ↥aux) \ fixed
  let restrict (q : Phase aux) : ↥free → Bool := fun x => q x.val
  have injective : Set.InjOn restrict (phases : Set (Phase aux)) := by
    intro p hp q hq agrees
    funext x
    by_cases pinned : x ∈ fixed
    · exact same p hp q hq x pinned
    · have member : x ∈ free := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, pinned⟩
      exact congrFun agrees ⟨x, member⟩
  have bound := Finset.card_le_card_of_injOn restrict
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) injective
  have freeCard : free.card = aux.card - fixed.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  simpa [Fintype.card_fun, freeCard] using bound

theorem pair_covered (valid : Valid aux blocks C) {v w : Nat}
    (left : v ∈ blocks false) (right : w ∈ blocks true) :
    ∃ q, v ∈ C false q ∧ w ∈ C true q := by
  let p : Picks blocks := fun
    | false => ⟨v, left⟩
    | true => ⟨w, right⟩
  obtain ⟨q, yes⟩ := valid.cover p
  exact ⟨q, yes false, yes true⟩

def rectangle (C : Choices Bool aux) (L R : Finset Nat) (q : Phase aux) : Finset (Nat × Nat) :=
  (L ∩ C false q) ×ˢ (R ∩ C true q)

theorem covered_rectangle_bound (C : Choices Bool aux) {L R : Finset Nat}
    (phases : Finset (Phase aux))
    (cover : ∀ v ∈ L, ∀ w ∈ R, ∃ q ∈ phases, v ∈ C false q ∧ w ∈ C true q) :
    L.card * R.card ≤ ∑ q ∈ phases, (rectangle C L R q).card := by
  classical
  have included : L ×ˢ R ⊆ phases.biUnion (rectangle C L R) := by
    rintro ⟨v, w⟩ present
    obtain ⟨left, right⟩ := Finset.mem_product.mp present
    obtain ⟨q, available, yesL, yesR⟩ := cover v left w right
    exact Finset.mem_biUnion.mpr ⟨q, available, Finset.mem_product.mpr
      ⟨Finset.mem_inter.mpr ⟨left, yesL⟩, Finset.mem_inter.mpr ⟨right, yesR⟩⟩⟩
  simpa only [Finset.card_product] using (Finset.card_le_card included).trans Finset.card_biUnion_le

theorem rectangle_cap (C : Choices Bool aux) (L R : Finset Nat) (q : Phase aux)
    {a b : Nat} (left : (C false q).card ≤ a) (right : (C true q).card ≤ b) :
    (rectangle C L R q).card ≤ a * b := by
  rw [rectangle, Finset.card_product]
  exact Nat.mul_le_mul ((Finset.card_le_card Finset.inter_subset_right).trans left)
    ((Finset.card_le_card Finset.inter_subset_right).trans right)

theorem sum_rectangle_cap (C : Choices Bool aux) (L R : Finset Nat) (phases : Finset (Phase aux))
    (m : Nat) (bound : ∀ q ∈ phases, (rectangle C L R q).card ≤ m) :
    ∑ q ∈ phases, (rectangle C L R q).card ≤ phases.card * m := by
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using Finset.sum_le_sum bound

theorem full_rectangle_cells (valid : Valid aux blocks C) {L R : Finset Nat}
    {phases : Finset (Phase aux)} (few : phases.card ≤ 4) (enough : 16 ≤ L.card * R.card)
    (cover : ∀ v ∈ L, ∀ w ∈ R, ∃ q ∈ phases, v ∈ C false q ∧ w ∈ C true q)
    {q : Phase aux} (available : q ∈ phases) : 4 ≤ (rectangle C L R q).card := by
  classical
  have cap (p : Phase aux) : (rectangle C L R p).card ≤ 4 :=
    rectangle_cap C L R p (choices_card_le_two valid false p) (choices_card_le_two valid true p)
  by_contra notFull
  have strict := Finset.sum_lt_sum (f := fun p => (rectangle C L R p).card)
    (g := fun _ => 4) (fun p _ => cap p) ⟨q, available, Nat.lt_of_not_ge notFull⟩
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at strict
  have total := covered_rectangle_bound C phases cover
  omega

theorem both_double_of_full_cell (valid : Valid aux blocks C) {L R : Finset Nat} {q : Phase aux}
    (full : 4 ≤ (rectangle C L R q).card) : 2 ≤ (C false q).card ∧ 2 ≤ (C true q).card := by
  constructor
  · by_contra tooSmall
    have tight := rectangle_cap C L R q (by omega : (C false q).card ≤ 1) (choices_card_le_two valid true q)
    omega
  · by_contra tooSmall
    have tight := rectangle_cap C L R q (choices_card_le_two valid false q) (by omega : (C true q).card ≤ 1)
    omega

end CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable
