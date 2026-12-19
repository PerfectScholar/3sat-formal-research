import ResidualMonotoneGuardRectangles

/-! Two six-element boundaries sharing four auxiliaries exceed the capacity of a quartercube.
The obstruction uses only finite counting and needs no SAT certificate. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

open Cslib.Logic.PL

variable {aux : Finset Nat} {blocks : Bool → Finset Nat} {C : Choices Bool aux}

private theorem block_live (sizes : ∀ i, 6 ≤ (blocks i).card) (i : Bool) : (blocks i).Nonempty :=
  Finset.card_pos.mp (by have enough := sizes i; omega)

private theorem complement_large {B s : Finset Nat} (size : 6 ≤ B.card) (small : s.card ≤ 2) :
    4 ≤ (B \ s).card := by
  have lower := Finset.card_le_card_sdiff_add_card (s := B) (t := s)
  omega

private theorem complement_product {L R s t : Finset Nat} (sizeL : 6 ≤ L.card) (sizeR : 6 ≤ R.card)
    (smallL : s.card ≤ 2) (smallR : t.card ≤ 2) : 16 ≤ (L \ s).card * (R \ t).card :=
  Nat.mul_le_mul (complement_large sizeL smallL) (complement_large sizeR smallR)

private theorem bool_not_ne (a : Bool) : (!a) ≠ a := by cases a <;> decide

private theorem avoiding_complements (valid : Valid aux blocks C)
    {x y : ↥aux} {a b : Bool} {s t : Finset Nat}
    (left : BoundedHalf C false x a s) (right : BoundedHalf C true y b t)
    {v w : Nat} (inLeft : v ∈ blocks false \ s) (inRight : w ∈ blocks true \ t) :
    ∃ q : Phase aux, q x = !a ∧ q y = !b ∧ v ∈ C false q ∧ w ∈ C true q := by
  obtain ⟨vBlock, vOutside⟩ := Finset.mem_sdiff.mp inLeft
  obtain ⟨wBlock, wOutside⟩ := Finset.mem_sdiff.mp inRight
  obtain ⟨q, vOn, wOn⟩ := pair_covered valid vBlock wBlock
  have flip : ∀ p r : Bool, p ≠ r → p = !r := by decide
  exact ⟨q, flip _ _ (fun same => vOutside (left.2 q same vOn)),
    flip _ _ (fun same => wOutside (right.2 q same wOn)), vOn, wOn⟩

theorem aligned_halves (valid : Valid aux blocks C) (sizes : ∀ i, 6 ≤ (blocks i).card)
    (few : aux.card ≤ 4) {x y : ↥aux} {a b : Bool} {s t : Finset Nat}
    (left : BoundedHalf C false x a s) (right : BoundedHalf C true y b t) : x = y ∧ a = b := by
  classical
  let L := blocks false \ s
  let R := blocks true \ t
  have leftCount : 4 ≤ L.card := complement_large (sizes false) left.1
  have rightCount : 4 ≤ R.card := complement_large (sizes true) right.1
  obtain ⟨v, inLeft⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  obtain ⟨w, inRight⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  by_cases sameCoordinate : x = y
  · subst y
    obtain ⟨q, first, second, _, _⟩ := avoiding_complements valid left right inLeft inRight
    have involution : ∀ p r : Bool, (!p) = (!r) → p = r := by decide
    exact ⟨rfl, involution a b (first.symm.trans second)⟩
  · let phases : Finset (Phase aux) := Finset.univ.filter (fun p => p x = !a ∧ p y = !b)
    have cover : ∀ v ∈ L, ∀ w ∈ R, ∃ p ∈ phases, v ∈ C false p ∧ w ∈ C true p := by
      intro v hv w hw
      obtain ⟨p, px, py, seenL, seenR⟩ := avoiding_complements valid left right hv hw
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, px, py⟩, seenL, seenR⟩
    have count : phases.card ≤ 4 := by
      have bound := phase_bound_of_fixed phases {x, y} (by
        intro p hp q hq z hz
        obtain ⟨px, py⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨qx, qy⟩ := (Finset.mem_filter.mp hq).2
        rcases Finset.mem_insert.mp hz with rfl | atY
        · exact px.trans qx.symm
        · obtain rfl := Finset.mem_singleton.mp atY
          exact py.trans qy.symm)
      have two : ({x, y} : Finset ↥aux).card = 2 := by simp [sameCoordinate]
      rw [two] at bound
      exact bound.trans (Nat.pow_le_pow_right (by decide) (by omega : aux.card - 2 ≤ 2))
    let q : Phase aux := fun z => if z = x then !a else if z = y then !b else avoidHalf C false z
    have atX : q x = !a := by simp [q]
    have reverse : y ≠ x := fun eq => sameCoordinate eq.symm
    have atY : q y = !b := by simp [q, reverse]
    have available : q ∈ phases := Finset.mem_filter.mpr ⟨Finset.mem_univ _, atX, atY⟩
    have enough : 16 ≤ L.card * R.card := Nat.mul_le_mul leftCount rightCount
    have full := full_rectangle_cells valid count enough cover available
    have double := (both_double_of_full_cell valid full).1
    obtain ⟨z, pool, forced⟩ := two_choices_force_half valid false q double
    have sideLarge : 4 < (blocks false).card := by have enough := sizes false; omega
    by_cases zx : z = x
    · subst z
      have same := halves_no_opposites valid (block_live sizes) sideLarge forced left
      exact (bool_not_ne a (atX.symm.trans same)).elim
    by_cases zy : z = y
    · subst z
      have contained : L ⊆ pool := by
        intro u hu
        obtain ⟨p, seen, offered, _⟩ := cover u hu w inRight
        have py := (Finset.mem_filter.mp seen).2.2
        exact forced.2 p (py.trans atY.symm) offered
      have contradiction := Finset.card_le_card contained
      have small := forced.1
      omega
    have qz : q z = avoidHalf C false z := by simp [q, zx, zy]
    exact (avoidHalf_avoids valid (block_live sizes) sideLarge forced qz.symm).elim

private theorem some_double (valid : Valid aux blocks C) (sizes : ∀ i, 6 ≤ (blocks i).card)
    (few : aux.card ≤ 4) (i : Bool) : ∃ q : Phase aux, 2 ≤ (C i q).card := by
  classical
  by_contra no
  push Not at no
  let phases : Finset (Phase aux) := Finset.univ
  have count : phases.card ≤ 16 := by
    have cap := phase_bound_of_fixed phases ∅ (by simp)
    simp only [Finset.card_empty, Nat.sub_zero] at cap
    exact cap.trans (Nat.pow_le_pow_right (by decide) few)
  have cover : ∀ v ∈ blocks false, ∀ w ∈ blocks true,
      ∃ q ∈ phases, v ∈ C false q ∧ w ∈ C true q := by
    intro v hv w hw
    obtain ⟨q, yesL, yesR⟩ := pair_covered valid hv hw
    exact ⟨q, Finset.mem_univ _, yesL, yesR⟩
  have lower := (Nat.mul_le_mul (sizes false) (sizes true)).trans (covered_rectangle_bound C phases cover)
  have upper := sum_rectangle_cap C (blocks false) (blocks true) phases 2 (by
    intro q _
    have one : (C i q).card ≤ 1 := by have h := no q; omega
    cases i with
    | false => exact rectangle_cap C _ _ _ one (choices_card_le_two valid true q)
    | true => exact rectangle_cap C _ _ _ (choices_card_le_two valid false q) one)
  omega

theorem five_aux_of_valid_table (valid : Valid aux blocks C) (sizes : ∀ i, 6 ≤ (blocks i).card) :
    5 ≤ aux.card := by
  classical
  by_contra short
  have few : aux.card ≤ 4 := by omega
  obtain ⟨pL, doubleL⟩ := some_double valid sizes few false
  obtain ⟨pR, doubleR⟩ := some_double valid sizes few true
  obtain ⟨x, s, left⟩ := two_choices_force_half valid false pL doubleL
  obtain ⟨y, t, right⟩ := two_choices_force_half valid true pR doubleR
  let a := pL x
  have same := aligned_halves valid sizes few left right
  have sameVal : a = pR y := same.2
  have rightAtX : BoundedHalf C true x a t := by rw [same.1, sameVal]; exact right
  let L := blocks false \ s
  let R := blocks true \ t
  let phases : Finset (Phase aux) := Finset.univ.filter (fun q => q x = !a)
  have cover : ∀ v ∈ L, ∀ w ∈ R, ∃ q ∈ phases, v ∈ C false q ∧ w ∈ C true q := by
    intro v hv w hw
    obtain ⟨q, pinned, _, seenL, seenR⟩ := avoiding_complements valid left rightAtX hv hw
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pinned⟩, seenL, seenR⟩
  have count : phases.card ≤ 8 := by
    have bound := phase_bound_of_fixed phases {x} (by
      intro q hq p hp z hz
      obtain rfl := Finset.mem_singleton.mp hz
      exact ((Finset.mem_filter.mp hq).2).trans (Finset.mem_filter.mp hp).2.symm)
    simp only [Finset.card_singleton] at bound
    exact bound.trans (Nat.pow_le_pow_right (by decide) (by omega : aux.card - 1 ≤ 3))
  have cellCap (q : Phase aux) (available : q ∈ phases) : (rectangle C L R q).card ≤ 1 := by
    have pin := (Finset.mem_filter.mp available).2
    have leftCap : (C false q).card ≤ 1 := by
      by_contra no
      obtain ⟨z, pool, forced⟩ := two_choices_force_half valid false q (by omega)
      obtain ⟨coordinate, value⟩ := aligned_halves valid sizes few forced rightAtX
      subst z
      exact bool_not_ne a (pin.symm.trans value)
    have rightCap : (C true q).card ≤ 1 := by
      by_contra no
      obtain ⟨z, pool, forced⟩ := two_choices_force_half valid true q (by omega)
      obtain ⟨coordinate, value⟩ := aligned_halves valid sizes few left forced
      subst z
      exact bool_not_ne a (pin.symm.trans value.symm)
    exact rectangle_cap C L R q leftCap rightCap
  have upper := sum_rectangle_cap C L R phases 1 cellCap
  have lower := covered_rectangle_bound C phases cover
  have need : 16 ≤ L.card * R.card := complement_product (sizes false) (sizes true) left.1 right.1
  omega

theorem five_aux_of_exact_positive {f : CNF Nat} (sizes : ∀ i, 6 ≤ (blocks i).card)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) (positive : ExteriorPositive f aux)
    (exact : RepresentsAll f aux blocks (fun _ => true)) (width : ∀ r ∈ f, r.length ≤ 3) :
    5 ≤ aux.card := by
  have large (i : Bool) : 4 ≤ (blocks i).card := (by decide : 4 ≤ 6).trans (sizes i)
  exact five_aux_of_valid_table (table_of_encoding positive exact large width apart) sizes

theorem five_aux_of_two_large_blocks {I : Type} {B : I → Finset Nat} {T : Choices I aux}
    (valid : Valid aux B T) (nonempty : ∀ i, (B i).Nonempty) {i j : I}
    (different : i ≠ j) (largeI : 6 ≤ (B i).card) (largeJ : 6 ≤ (B j).card) : 5 ≤ aux.card := by
  classical
  let side : Bool → I := fun b => if b then j else i
  let pairBlocks := fun b => B (side b)
  let pairTable : Choices Bool aux := fun b => T (side b)
  have projected : Valid aux pairBlocks pairTable := by
    refine ⟨fun b q => valid.inBlock (side b) q, ?_, fun b q => valid.cuts (side b) q⟩
    intro p
    let lift : Picks B := fun t =>
      if same : t = i then ⟨(p false).val, same.symm ▸ (p false).property⟩ else
      if same : t = j then ⟨(p true).val, same.symm ▸ (p true).property⟩ else
      ⟨(nonempty t).choose, (nonempty t).choose_spec⟩
    obtain ⟨q, covers⟩ := valid.cover lift
    refine ⟨q, ?_⟩
    intro b
    cases b
    · simpa [pairTable, side, lift] using covers i
    · have reverse : j ≠ i := fun eq => different eq.symm
      simpa [pairTable, side, lift, reverse] using covers j
  apply five_aux_of_valid_table projected
  intro b
  cases b
  · exact largeI
  · exact largeJ

theorem five_aux_of_exact_positive_two_large {I : Type} [Fintype I] {B : I → Finset Nat}
    {f : CNF Nat} (sizes : ∀ i, 4 ≤ (B i).card)
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) (positive : ExteriorPositive f aux)
    (exact : RepresentsAll f aux B (fun _ => true)) (width : ∀ r ∈ f, r.length ≤ 3)
    {i j : I} (different : i ≠ j) (largeI : 6 ≤ (B i).card) (largeJ : 6 ≤ (B j).card) :
    5 ≤ aux.card := by
  have nonempty (i : I) : (B i).Nonempty := Finset.card_pos.mp (by have h := sizes i; omega)
  exact five_aux_of_two_large_blocks (table_of_encoding positive exact sizes width apart)
    nonempty different largeI largeJ

end CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable.aligned_halves
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable.five_aux_of_exact_positive
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable.five_aux_of_exact_positive_two_large
