import ResidualColourTwoPortDiscoveryRun

/-! A two-port search also covers regions with fewer than two actual attachments. -/
namespace CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery

private theorem second_name {xs : List Nat} (differentNames : xs.Nodup) (two : 2 ≤ xs.length) (a : Nat) :
    ∃ b ∈ xs,b ≠ a := by
  by_contra missing
  have subset : xs ⊆ [a] := by
    intro b hb
    have same : b = a := by by_contra he; exact missing ⟨b,hb,he⟩
    exact List.mem_singleton.mpr same
  have upper := differentNames.length_le_of_subset subset
  simp only [List.length_cons,List.length_nil] at upper
  omega

private theorem choose_two {xs ys : List Nat} (uniqueX : xs.Nodup) (uniqueY : ys.Nodup) (sub : ys ⊆ xs)
    (two : 2 ≤ xs.length) (small : ys.length ≤ 2) :
    ∃ u ∈ xs,∃ v ∈ xs,u ≠ v ∧ ∀ w ∈ ys,w = u ∨ w = v := by
  cases ys with
  | nil =>
    obtain ⟨u,hu,_⟩ := second_name uniqueX two 0
    obtain ⟨v,hv,ne⟩ := second_name uniqueX two u
    exact ⟨u,hu,v,hv,ne.symm,by simp⟩
  | cons u ys =>
    have hu := sub List.mem_cons_self
    cases ys with
    | nil =>
      obtain ⟨v,hv,ne⟩ := second_name uniqueX two u
      exact ⟨u,hu,v,hv,ne.symm,fun _ hin => .inl (List.mem_singleton.mp hin)⟩
    | cons v ys =>
      have hv := sub (List.mem_cons_of_mem _ List.mem_cons_self)
      have distinct : u ≠ v := fun same => (List.nodup_cons.mp uniqueY).1 (same ▸ List.mem_cons_self)
      have empty : ys = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at small
        omega
      subst ys
      exact ⟨u,hu,v,hv,distinct,by simp⟩

private theorem whole_graph_offer {g : Graph} {cap : Nat} (many : 2 < g.1.dedup.length)
    (bounded : g.1.dedup.length ≤ cap+2) : locate cap g ≠ none := by
  obtain ⟨u,v,r,eq⟩ : ∃ u v r,g.1.dedup = u::v::r := by
    cases h : g.1.dedup with
    | nil => simp [h] at many
    | cons u rest =>
      cases rest with
      | nil => simp [h] at many
      | cons v r => exact ⟨u,v,r,rfl⟩
  have present (x : Nat) : x ∈ g.1 ↔ x = u ∨ x = v ∨ x ∈ r := by
    rw [← List.mem_dedup (l := g.1),eq]
    simp only [List.mem_cons]
  have unique : (u::v::r).Nodup := eq ▸ List.nodup_dedup g.1
  obtain ⟨hu,unique'⟩ := List.nodup_cons.mp unique
  have hv := (List.nodup_cons.mp unique').1
  have apart : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
  have notEmpty : r ≠ [] := by
    intro h
    simp [eq,h] at many
  have small : r.length ≤ cap := by
    simp only [eq,List.length_cons] at bounded
    omega
  have closed : Enclosed g (u,v) r :=
    ⟨(present u).mpr (.inl rfl),(present v).mpr (.inr (.inl rfl)),apart,
      fun x used => (present x).mpr (.inr (.inr used)),fun h => hu (List.mem_cons_of_mem _ h),hv,
      fun _ _ y hy _ => (present y).mp hy⟩
  exact locate_complete (eligibleRegion_exact.mpr ⟨⟨notEmpty,small⟩,closed⟩)

theorem locate_from_at_most_two {g : Graph} {cap : Nat} {boundary region : List Nat}
    (many : 2 < g.1.dedup.length) (nonempty : region ≠ []) (small : region.length ≤ cap)
    (contained : region ⊆ g.1) (ports : boundary.length ≤ 2)
    (closed : ∀ x ∈ region,∀ y ∈ g.1,adjacent g x y = true → y ∈ boundary ∨ y ∈ region) :
    locate cap g ≠ none := by
  let outside := g.1.dedup.filter fun v => !region.contains v
  have outside_mem {v : Nat} : v ∈ outside ↔ v ∈ g.1 ∧ v ∉ region := by simp [outside]
  by_cases hasTwo : 2 ≤ outside.length
  · let live := outside.filter boundary.contains
    have liveSubset : live ⊆ outside := List.filter_sublist.subset
    have liveUnique : live.Nodup := (List.nodup_dedup g.1).filter _ |>.filter _
    have liveLength : live.length ≤ 2 := (liveUnique.length_le_of_subset
      (fun _ used => List.contains_iff_mem.mp (List.mem_filter.mp used).2)).trans ports
    obtain ⟨a,ha,b,hb,apart,cover⟩ := choose_two ((List.nodup_dedup g.1).filter _) liveUnique liveSubset hasTwo liveLength
    have close : Enclosed g (a,b) region := by
      have u := outside_mem.mp ha
      have v := outside_mem.mp hb
      refine ⟨u.1,v.1,apart,contained,u.2,v.2,?_⟩
      intro x hx y hy edge
      by_cases yInside : y ∈ region
      · exact .inr (.inr yInside)
      · have use : y ∈ boundary := (closed x hx y hy edge).resolve_right yInside
        have liveY : y ∈ live := List.mem_filter.mpr ⟨outside_mem.mpr ⟨hy,yInside⟩,List.contains_iff_mem.mpr use⟩
        exact (cover y liveY).imp_right Or.inl
    exact locate_complete (eligibleRegion_exact.mpr ⟨⟨nonempty,small⟩,close⟩)
  · have confines : g.1.dedup ⊆ region ++ outside := by
      intro x used
      by_cases present : x ∈ region
      · exact List.mem_append_left _ present
      · exact List.mem_append_right _ (outside_mem.mpr ⟨List.mem_dedup.mp used,present⟩)
    have upper := (List.nodup_dedup g.1).length_le_of_subset confines
    simp only [List.length_append] at upper
    exact whole_graph_offer many (by omega)

theorem iterate_names_sublist (cap n : Nat) {g h : Graph} (found : (advance cap)^[n] (some g) = some h) :
    h.1.Sublist g.1 := by
  induction n generalizing h with
  | zero => obtain rfl := Option.some.inj found; exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at found
    cases middle : (advance cap)^[n] (some g) with
    | none => simp [advance,middle] at found
    | some mid =>
      rw [middle] at found
      rcases step_progress (show step cap mid = some h from found) with rfl | ⟨sub,_,_⟩
      · exact ih middle
      · exact sub.trans (ih middle)

theorem run_names_sublist {cap : Nat} {g h : Graph} (found : run cap g = some h) : h.1.Sublist g.1 :=
  iterate_names_sublist cap (fuel g) (g := PairQuotient.normalize g) (h := h) found

attribute [local irreducible] step locate in
theorem run_strict_from_offer {cap : Nat} {g h : Graph}
    (eligible : locate cap (PairQuotient.normalize g) ≠ none) (found : run cap g = some h) :
    h.1.length < g.1.length := by
  unfold run fuel at found
  rw [Function.iterate_succ_apply] at found
  cases first : step cap (PairQuotient.normalize g) with
  | none =>
    change (advance cap)^[g.1.length] (advance cap (some (PairQuotient.normalize g))) = some h at found
    rw [show advance cap (some (PairQuotient.normalize g)) = none from first,Function.iterate_fixed (f := advance cap) (x := none) rfl] at found
    contradiction
  | some mid =>
    have tail : (advance cap)^[g.1.length] (some mid) = some h := by
      change (advance cap)^[g.1.length] (advance cap (some (PairQuotient.normalize g))) = some h at found
      rwa [show advance cap (some (PairQuotient.normalize g)) = some mid from first] at found
    have later := (iterate_names_sublist cap _ tail).length_le
    rcases step_progress first with same | ⟨_,_,less⟩
    · have fixed : step cap (PairQuotient.normalize g) = some (PairQuotient.normalize g) :=
        first.trans (congrArg some same)
      exact (eligible ((step_fixed_iff cap _).mp fixed)).elim
    · exact lt_of_le_of_lt later less

end CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery
