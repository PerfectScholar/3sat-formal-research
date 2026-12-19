import AffineIntersectionRankBoard

/-! Compare two equally deep overlaps before building their intersections. -/
namespace AffineIntersectionRank.Controls

open AffinePivotDefect AffineScopeJoin Module

variable {I V : Type} [DecidableEq I] [AddCommGroup V] [Module F₂ V] [Fintype (Witness V)]

omit [DecidableEq I] [Fintype (Witness V)] in
theorem all_match_iff (S : Scopes I V) (target : (i : I) → Section (S i))
    (all : Finset I) (x : Witness V) :
    matching S target all x = all ↔ ∀ i ∈ all, hits S target i x := by
  classical
  constructor
  · intro same i hi
    have h : i ∈ matching S target all x := same.symm ▸ hi
    exact (Finset.mem_filter.mp h).2
  · intro allFit
    exact Finset.filter_eq_self.mpr allFit

theorem shared_anchor_full_family (S : Scopes I V) (target : (i : I) → Section (S i))
    (all : Finset I) (essential : ∀ i ∈ all, ¬ S i ≤ scope S (all.erase i))
    (x : Witness V) (fits : ∀ i ∈ all, hits S target i x) :
    (intersections S target all).card = 2 ^ all.card := by
  classical
  have low := matched_intersections_lower S target (base := all) (all := all) (fun _ h => h) essential x
  rw [(all_match_iff S target all x).mpr fits] at low
  refine Nat.le_antisymm ?_ low
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by rw [Finset.card_powerset]))

omit [DecidableEq I] [Fintype (Witness V)] in
theorem repeated_uses_one_scope (U : Submodule F₂ V) {all : Finset I} (nonempty : all.Nonempty) :
    scope (fun _ => U) all = U := by
  obtain ⟨i,hi⟩ := nonempty
  refine le_antisymm (Finset.sup_le fun _ _ => le_rfl) ?_
  exact Finset.le_sup (f := fun _ => U) hi

theorem repeated_keys_le_two (U : Submodule F₂ V) (value : Section U) (all : Finset I) :
    (intersections (fun _ => U) (fun _ => value) all).card ≤ 2 := by
  classical
  let a : Finset (Witness V) := Finset.univ
  let b : Finset (Witness V) := Finset.univ.filter fun x => x.comp U.subtype = value
  have sub : intersections (fun _ => U) (fun _ => value) all ⊆ {a,b} := by
    intro t ht
    obtain ⟨xs,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    by_cases empty : xs = ∅
    · subst xs
      have eq : cell (fun _ : I => U) (fun _ => value) (∅ : Finset I) = a := by
        ext x
        simp [mem_cell,a]
      exact Finset.mem_insert.mpr (.inl eq)
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have eq : cell (fun _ : I => U) (fun _ => value) xs = b := by
        ext x
        simp only [mem_cell,b,Finset.mem_filter,Finset.mem_univ,true_and,hits]
        exact ⟨fun h => h i hi,fun h _ _ => h⟩
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr eq))
  exact (Finset.card_le_card sub).trans (by
    have bound := Finset.card_insert_le a ({b} : Finset (Finset (Witness V)))
    simpa only [Finset.card_singleton] using bound)

omit [DecidableEq I] [Fintype (Witness V)] in
theorem repeated_all_hit (U : Submodule F₂ V) (value : Section U) (all : Finset I) :
    ∃ x : Witness V, matching (fun _ => U) (fun _ => value) all x = all := by
  obtain ⟨x,ok⟩ := restriction_onto U value
  exact ⟨x,(all_match_iff _ _ _ _).mpr fun _ _ => ok⟩

end AffineIntersectionRank.Controls

#print axioms AffineIntersectionRank.Controls.shared_anchor_full_family
#print axioms AffineIntersectionRank.Controls.repeated_keys_le_two
