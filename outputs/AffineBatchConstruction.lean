import AffineBatchGirth

/-! Pair the rows in a zero-sum witness. Fixing all pair sums and an
    optional singleton removes more rows than the dimension it consumes. -/

namespace AffineBatchProjection

open AffinePivotDefect Module
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module F₂ V]

def pairSums : List V → List V
  | [] => []
  | [a] => [a]
  | a :: b :: tail => (a + b) :: pairSums tail

def removals : List V → List V
  | [] => []
  | [a] => [a]
  | a :: _ :: tail => a :: removals tail

omit [Module F₂ V] in
theorem pairSums_length : ∀ rows : List V, (pairSums rows).length = (rows.length + 1) / 2
  | [] => by simp [pairSums]
  | [_] => by simp [pairSums]
  | _ :: _ :: tail => by
    simp only [pairSums, List.length_cons, pairSums_length tail]
    omega

omit [AddCommGroup V] [Module F₂ V] in
theorem removals_length : ∀ rows : List V, (removals rows).length = (rows.length + 1) / 2
  | [] => by simp [removals]
  | [_] => by simp [removals]
  | _ :: _ :: tail => by
    simp only [removals, List.length_cons, removals_length tail]
    omega

omit [Module F₂ V] in
theorem pairSums_sum : ∀ rows : List V, (pairSums rows).sum = rows.sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: tail => by
    simp only [pairSums, List.sum_cons, pairSums_sum tail, add_assoc]

omit [AddCommGroup V] [Module F₂ V] in
theorem removals_sublist : ∀ rows : List V, (removals rows).Sublist rows
  | [] => .slnil
  | [_] => List.Sublist.refl _
  | a :: b :: tail => .cons_cons a (.cons b (removals_sublist tail))

private theorem removed_has_replacement (H : Submodule F₂ V) :
    ∀ (rows : List V), rows.Nodup → (∀ t ∈ pairSums rows, t ∈ H) →
      ∀ r ∈ removals rows, H.mkQ r = 0 ∨
        ∃ replacement ∈ rows, replacement ∉ removals rows ∧ H.mkQ replacement = H.mkQ r
  | [], _, _, r, member => by simp [removals] at member
  | [a], _, inside, r, member => by
    have equal : r = a := by simpa [removals] using member
    subst r
    exact Or.inl ((quotient_eq_zero H a).mpr (inside a (by simp [pairSums])))
  | a :: b :: tail, unique, inside, r, member => by
    obtain ⟨freshA, remaining⟩ := List.nodup_cons.mp unique
    obtain ⟨freshB, tailUnique⟩ := List.nodup_cons.mp remaining
    have different : b ≠ a := fun same => freshA (by simp [same])
    rcases List.mem_cons.mp member with rfl | later
    · right
      refine ⟨b, by simp, ?_, (quotient_eq_of_sum_mem H (inside (r + b) (by simp [pairSums]))).symm⟩
      intro bad
      exact (List.mem_cons.mp bad).elim different (fun h => freshB ((removals_sublist tail).subset h))
    · have tailInside (t : V) (entry : t ∈ pairSums tail) : t ∈ H :=
        inside t (by simp [pairSums, entry])
      rcases removed_has_replacement H tail tailUnique tailInside r later with zero | ⟨w, hw, stays, same⟩
      · exact Or.inl zero
      · right
        refine ⟨w, by simp [hw], ?_, same⟩
        intro bad
        rcases List.mem_cons.mp bad with rfl | inTail
        · exact freshA (by simp [hw])
        · exact stays inTail

private theorem sum_list_mem (H : Submodule F₂ V) (rows : List V)
    (inside : ∀ r ∈ rows, r ∈ H) : rows.sum ∈ H := by
  induction rows with
  | nil => exact H.zero_mem
  | cons head tail ih =>
    exact H.add_mem (inside head (by simp)) (ih (fun r hr => inside r (by simp [hr])))

private theorem directions_rank_bound [DecidableEq V] (rows : List V) (nonempty : rows ≠ [])
    (zero : rows.sum = 0) :
    finrank F₂ (Submodule.span F₂ ((pairSums rows).toFinset : Set V)) + 1 ≤ (rows.length + 1) / 2 := by
  have count := pairSums_length rows
  have positive : 0 < (rows.length + 1) / 2 := by
    have length : rows.length ≠ 0 := fun h => nonempty (List.length_eq_zero_iff.mp h)
    omega
  cases eq : pairSums rows with
  | nil =>
    simp [eq] at count
    omega
  | cons head tail =>
    have summed := (pairSums_sum rows).trans zero
    rw [eq, List.sum_cons] at summed
    have dependent : head = tail.sum := add_right_cancel (summed.trans (add_self_zero tail.sum).symm)
    have remaining : head ∈ Submodule.span F₂ (tail.toFinset : Set V) := by
      rw [dependent]
      exact sum_list_mem _ _ (fun v hv => Submodule.subset_span (List.mem_toFinset.mpr hv))
    have rank := finrank_span_finset_le_card (R := F₂) tail.toFinset
    change finrank F₂ (Submodule.span F₂ (tail.toFinset : Set V)) ≤ tail.toFinset.card at rank
    have lengthBound := List.toFinset_card_le tail
    rw [eq, List.length_cons] at count
    rw [List.toFinset_cons, Finset.coe_insert, Submodule.span_insert_eq_span remaining]
    omega

private theorem drops_if_covered [DecidableEq V] (H : Submodule F₂ V) [Module.Finite F₂ H]
    (s remove : Finset V) (inside : remove ⊆ s)
    (coverage : projectedRows H s ⊆ projectedRows H (s \ remove))
    (paid : finrank F₂ H < remove.card) : defect (projectedRows H s) < defect s := by
  classical
  have rest : (projectedRows H (s \ remove)).card ≤ (s \ remove).card :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_image_le
  have projected : (projectedRows H s).card ≤ s.card - remove.card := by
    rw [← Finset.card_sdiff_of_subset inside]
    exact (Finset.card_le_card coverage).trans rest
  have effective : finrank F₂ (Submodule.span F₂ (s : Set V) ⊓ H : Submodule F₂ V) ≤ finrank F₂ H :=
    Submodule.finrank_mono inf_le_right
  have removeLe := Finset.card_le_card inside
  exact (defect_drop_iff H s).mpr (by omega)

/-- A zero-sum witness of length g yields a batch of rank at most
    ceil(g/2)-1 which strictly reduces the defect. -/
theorem batch_of_zero_sum (s : Finset V) (rows : List V) (nonempty : rows ≠ [])
    (unique : rows.Nodup) (inside : ∀ v ∈ rows, v ∈ s) (zero : rows.sum = 0) :
    ∃ H : Submodule F₂ V, finrank F₂ H + 1 ≤ (rows.length + 1) / 2 ∧
      defect (projectedRows H s) < defect s := by
  classical
  let H := Submodule.span F₂ ((pairSums rows).toFinset : Set V)
  let remove := (removals rows).toFinset
  have rankBound : finrank F₂ H + 1 ≤ (rows.length + 1) / 2 :=
    directions_rank_bound rows nonempty zero
  have removedCount : remove.card = (rows.length + 1) / 2 :=
    (List.toFinset_card_of_nodup ((removals_sublist rows).nodup unique)).trans (removals_length rows)
  have insideS : remove ⊆ s := fun v hv =>
    inside v ((removals_sublist rows).subset (List.mem_toFinset.mp hv))
  have coverage : projectedRows H s ⊆ projectedRows H (s \ remove) := by
    intro y hy
    obtain ⟨nonzero, v, hv, same⟩ := (mem_projectedRows H s _).mp hy
    apply (mem_projectedRows H (s \ remove) _).mpr
    refine ⟨nonzero, ?_⟩
    by_cases excluded : v ∈ remove
    · have sums : ∀ t ∈ pairSums rows, t ∈ H :=
        fun t ht => Submodule.subset_span (List.mem_toFinset.mpr ht)
      rcases removed_has_replacement H rows unique sums v (List.mem_toFinset.mp excluded)
        with vanish | ⟨other, appears, stays, eq⟩
      · exact False.elim (nonzero (same.symm.trans vanish))
      · exact ⟨other, Finset.mem_sdiff.mpr ⟨inside other appears, fun h => stays (List.mem_toFinset.mp h)⟩,
          eq.trans same⟩
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, excluded⟩, same⟩
  exact ⟨H, rankBound, drops_if_covered H s remove insideS coverage (by omega)⟩

private theorem dependent_has_zero_sum (t : Finset V)
    (dependent : ¬LinearIndepOn F₂ id (t : Set V)) :
    ∃ rows : List V, rows.Nodup ∧ rows ≠ [] ∧ rows.length ≤ t.card ∧
      (∀ r ∈ rows, r ∈ t) ∧ rows.sum = 0 := by
  classical
  have notLi : ¬LinearIndependent F₂ (fun v : t => v.val) := dependent
  obtain ⟨coeff, total, i, nonzero⟩ := Fintype.not_linearIndependent_iff.mp notLi
  let active := (Finset.univ : Finset t).filter (fun x => coeff x ≠ 0)
  let chosen := active.image Subtype.val
  have activeSum : (∑ v ∈ active, v.val) = 0 := by
    change (∑ v ∈ (Finset.univ : Finset t).filter (fun x => coeff x ≠ 0), v.val) = 0
    rw [Finset.sum_filter]
    have terms (v : t) : (if coeff v ≠ 0 then v.val else 0) = coeff v • v.val := by
      rcases bit_cases (coeff v) with bit | bit <;> simp [bit]
    simpa only [terms] using total
  have chosenSum : (∑ v ∈ chosen, v) = 0 := by
    change (∑ v ∈ active.image Subtype.val, v) = 0
    rw [Finset.sum_image]
    · exact activeSum
    · intro u _ v _ same
      exact Subtype.ext same
  have contains : i.val ∈ chosen :=
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero⟩, rfl⟩
  have small : chosen.card ≤ t.card := by
    calc
      chosen.card ≤ active.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset t).card := Finset.card_filter_le _ _
      _ = t.card := by simp
  refine ⟨chosen.toList, Finset.nodup_toList _, ?_, by simpa using small, ?_, ?_⟩
  · intro empty
    have atLeast : i.val ∈ chosen.toList := Finset.mem_toList.mpr contains
    simp [empty] at atLeast
  · intro r hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hr)
    exact v.property
  · calc
      chosen.toList.sum = (∑ v ∈ chosen, v) := by
        change chosen.val.toList.sum = (chosen.val.map id).sum
        simp
      _ = 0 := chosenSum

/-- The threshold version of the exact optimum: budget h is sufficient
    iff a nonempty zero-sum support of size at most 2(h+1) exists. -/
theorem batch_budget_iff_short_relation [Module.Finite F₂ V] (s : Finset V) (h : Nat) :
    (∃ H : Submodule F₂ V, finrank F₂ H ≤ h ∧ defect (projectedRows H s) < defect s) ↔
      ∃ rows : List V, rows.Nodup ∧ rows ≠ [] ∧ rows.length ≤ 2 * (h + 1) ∧
        (∀ r ∈ rows, r ∈ s) ∧ rows.sum = 0 := by
  constructor
  · rintro ⟨H, budget, lowers⟩
    obtain ⟨t, subset, cardBound, dep⟩ := short_dependency_of_batch_drop H s lowers
    obtain ⟨rows, unique, nonempty, size, inside, zero⟩ := dependent_has_zero_sum t dep
    have effective : finrank F₂ (Submodule.span F₂ (s : Set V) ⊓ H : Submodule F₂ V) ≤ finrank F₂ H :=
      Submodule.finrank_mono inf_le_right
    exact ⟨rows, unique, nonempty, by omega, fun r hr => subset (inside r hr), zero⟩
  · rintro ⟨rows, unique, nonempty, size, inside, zero⟩
    obtain ⟨H, limit, lowers⟩ := batch_of_zero_sum s rows nonempty unique inside zero
    exact ⟨H, by omega, lowers⟩

/-- With pivots drawn from the rows themselves, fix all but two rows in a
    zero-sum witness and merge the remaining pair. -/
theorem active_batch_of_zero_sum (s : Finset V) (noZero : (0 : V) ∉ s) (rows : List V)
    (nonempty : rows ≠ []) (unique : rows.Nodup)
    (inside : ∀ v ∈ rows, v ∈ s) (zero : rows.sum = 0) :
    ∃ basis : Finset V, basis ⊆ s ∧ basis.card + 2 = rows.length ∧
      defect (projectedRows (Submodule.span F₂ (basis : Set V)) s) < defect s := by
  classical
  match rows with
  | [] => exact False.elim (nonempty rfl)
  | [a] =>
    have az : a = 0 := by simpa using zero
    exact False.elim (noZero (az ▸ inside a (by simp)))
  | a :: b :: tail =>
    obtain ⟨freshA, rest⟩ := List.nodup_cons.mp unique
    obtain ⟨freshB, uniqueTail⟩ := List.nodup_cons.mp rest
    let basis := tail.toFinset
    let H := Submodule.span F₂ (basis : Set V)
    let remove := insert a basis
    have aFresh : a ∉ basis := fun h => freshA (List.mem_cons_of_mem _ (List.mem_toFinset.mp h))
    have aS := inside a (by simp)
    have bS := inside b (by simp)
    have basisIn : basis ⊆ s := fun u hu => inside u (by simp [List.mem_toFinset.mp hu])
    have bNotRemoved : b ∉ remove := by
      intro removed
      rcases Finset.mem_insert.mp removed with equal | tailMember
      · exact freshA (by simp [equal])
      · exact freshB (List.mem_toFinset.mp tailMember)
    have aPlus : a + b ∈ H := by
      have total : (a + b) + tail.sum = 0 := by simpa [add_assoc] using zero
      have eq : a + b = tail.sum := add_right_cancel (total.trans (add_self_zero tail.sum).symm)
      rw [eq]
      exact sum_list_mem H tail (fun x hx => Submodule.subset_span (List.mem_toFinset.mpr hx))
    have coverage : projectedRows H s ⊆ projectedRows H (s \ remove) := by
      intro q hq
      obtain ⟨neq, v, member, same⟩ := (mem_projectedRows H s q).mp hq
      apply (mem_projectedRows H (s \ remove) q).mpr
      refine ⟨neq, ?_⟩
      by_cases dropped : v ∈ remove
      · rcases Finset.mem_insert.mp dropped with rfl | tailMember
        · exact ⟨b, Finset.mem_sdiff.mpr ⟨bS, bNotRemoved⟩,
            (quotient_eq_of_sum_mem H aPlus).symm.trans same⟩
        · exact False.elim (neq (same.symm.trans
            ((quotient_eq_zero H v).mpr (Submodule.subset_span tailMember))))
      · exact ⟨v, Finset.mem_sdiff.mpr ⟨member, dropped⟩, same⟩
    have rank := finrank_span_finset_le_card (R := F₂) basis
    change finrank F₂ H ≤ basis.card at rank
    have count : remove.card = basis.card + 1 := Finset.card_insert_of_notMem aFresh
    have pCount : basis.card + 2 = (a :: b :: tail).length := by
      rw [List.toFinset_card_of_nodup uniqueTail]
      rfl
    exact ⟨basis, basisIn, pCount,
      drops_if_covered H s remove (Finset.insert_subset_iff.mpr ⟨aS, basisIn⟩) coverage (by omega)⟩

theorem active_batch_budget_iff_short_relation (s : Finset V) (noZero : (0 : V) ∉ s) (h : Nat) :
    (∃ basis : Finset V, basis ⊆ s ∧ basis.card ≤ h ∧
      defect (projectedRows (Submodule.span F₂ (basis : Set V)) s) < defect s) ↔
      ∃ rows : List V, rows.Nodup ∧ rows ≠ [] ∧ rows.length ≤ h + 2 ∧
        (∀ r ∈ rows, r ∈ s) ∧ rows.sum = 0 := by
  constructor
  · rintro ⟨basis, included, size, lowers⟩
    obtain ⟨t, subset, cardBound, dep⟩ := short_dependency_of_active_batch_drop s basis included lowers
    obtain ⟨rows, unique, nonempty, len, inside, zero⟩ := dependent_has_zero_sum t dep
    exact ⟨rows, unique, nonempty, by omega, fun r hr => subset (inside r hr), zero⟩
  · rintro ⟨rows, unique, nonempty, size, inside, zero⟩
    obtain ⟨basis, included, count, lowers⟩ := active_batch_of_zero_sum s noZero rows nonempty unique inside zero
    exact ⟨basis, included, by omega, lowers⟩

end AffineBatchProjection

#print axioms AffineBatchProjection.batch_of_zero_sum
#print axioms AffineBatchProjection.batch_budget_iff_short_relation
#print axioms AffineBatchProjection.active_batch_budget_iff_short_relation
