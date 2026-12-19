import ResidualColourHallPeel

namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel

def step (q : State) (live : List Nat) : List Nat := keep (induce q.1 live,q.2)

theorem step_sublist (q : State) (xs : List Nat) : (step q xs).Sublist xs := List.filter_sublist

theorem step_projection {q : State} {ys : List Nat} (before : Projection q ys) :
    Projection q (step q ys) := by
  intro f
  let subQ : State := (induce q.1 ys,q.2)
  have names : step q ys ⊆ ys := (step_sublist q ys).subset
  have once := keep_projection subQ f
  change Fits (induce (induce q.1 ys) (step q ys),q.2) f ↔
    ∃ h, Fits (induce q.1 ys,q.2) h ∧ ∀ u ∈ step q ys,h u = f u at once
  rw [OnePortPeel.induce_twice names] at once
  constructor
  · intro fit
    obtain ⟨middle,down,agrees⟩ := once.mp fit
    obtain ⟨out,old,beforeAgrees⟩ := (before middle).mp down
    exact ⟨out,old,fun u used => (beforeAgrees u (names used)).trans (agrees u used)⟩
  · rintro ⟨out,original,agrees⟩
    have keepValues := (before out).mpr ⟨out,original,fun _ _ => rfl⟩
    exact once.mpr ⟨out,keepValues,agrees⟩

private theorem base_projection (q : State) : Projection q q.1.1 := by
  intro f
  rw [fits_induced_all]
  constructor
  · exact fun old => ⟨f,old,fun _ _ => rfl⟩
  · rintro ⟨h,fit,agrees⟩
    refine ⟨fun x hx y hy edge equal => fit.1 x hx y hy edge ?_,
      fun v hv => agrees v hv ▸ fit.2 v hv⟩
    rw [agrees x hx,agrees y hy]
    exact equal

private theorem stable {q : State} (n : Nat) (xs : List Nat) (bound : xs.length < n) :
    step q ((step q)^[n] xs) = (step q)^[n] xs := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    by_cases same : step q xs = xs
    · rw [Function.iterate_fixed same,same]
    · have sub := step_sublist q xs
      have strict : (step q xs).length < xs.length := lt_of_le_of_ne sub.length_le (fun eq => same (sub.eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih (step q xs) (by omega)

def survivors (q : State) : List Nat := (step q)^[q.1.1.length+1] q.1.1

def reduce (q : State) : State := (induce q.1 (survivors q),q.2)

theorem survivors_sublist (q : State) : (survivors q).Sublist q.1.1 := by
  have every (n : Nat) : ((step q)^[n] q.1.1).Sublist q.1.1 := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist ..).trans ih
  exact every _

theorem survivors_fixed (q : State) : step q (survivors q) = survivors q :=
  stable _ _ (Nat.lt_succ_self _)

theorem survivors_projection (q : State) : Projection q (survivors q) := by
  have every (n : Nat) : Projection q ((step q)^[n] q.1.1) := by
    induction n with
    | zero => exact base_projection q
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_projection ih
  exact every _

theorem reduce_exact (q : State) : Feasible (reduce q) ↔ Feasible q := by
  constructor
  · rintro ⟨f,rest⟩
    obtain ⟨h,fit,_⟩ := (survivors_projection q f).mp rest
    exact ⟨h,fit⟩
  · rintro ⟨f,fit⟩
    exact ⟨f,(survivors_projection q f).mpr ⟨f,fit,fun _ _ => rfl⟩⟩

private theorem narrower_offers {q : State} {xs ys cs : List Nat} {v : Nat}
    (sub : xs ⊆ ys) (live : v ∈ xs) :
    offers (q.2,neighbourhood (induce q.1 xs) v) cs ⊆
      offers (q.2,neighbourhood (induce q.1 ys) v) cs := by
  intro u used
  obtain ⟨near,valid⟩ := mem_offers.mp used
  obtain ⟨listed,edge⟩ := mem_neighbourhood.mp near
  have before := (induced_adjacent (g := q.1) live listed).symm.trans edge
  have still := (induced_adjacent (g := q.1) (sub live) (sub listed)).trans before
  exact mem_offers.mpr ⟨mem_neighbourhood.mpr ⟨sub listed,still⟩,valid⟩

theorem removable_under_restriction {q : State} {xs ys : List Nat} {v : Nat}
    (sub : xs ⊆ ys) (live : v ∈ xs) (erase : removable (induce q.1 ys,q.2) v = true) :
    removable (induce q.1 xs,q.2) v = true := by
  obtain ⟨noLoop,cs,listed,allowed,short⟩ := removable_exact.mp erase
  have sameLoop := (induced_adjacent (g := q.1) live live).trans
    (induced_adjacent (g := q.1) (sub live) (sub live)).symm
  have enough := Finset.card_le_card (show
      (offers (q.2,neighbourhood (induce q.1 xs) v) cs).toFinset ⊆
      (offers (q.2,neighbourhood (induce q.1 ys) v) cs).toFinset from fun _ used =>
        List.mem_toFinset.mpr (narrower_offers sub live (List.mem_toFinset.mp used)))
  rw [List.toFinset_card_of_nodup (offers_nodup (induce q.1 xs,q.2) v cs),
    List.toFinset_card_of_nodup (offers_nodup (induce q.1 ys,q.2) v cs)] at enough
  exact removable_exact.mpr ⟨sameLoop.trans noLoop,cs,listed,allowed,enough.trans_lt short⟩

def StableInside (q : State) (xs : List Nat) : Prop :=
  xs ⊆ q.1.1 ∧ ∀ v ∈ xs,removable (induce q.1 xs,q.2) v = false

theorem stable_subset_step {q : State} {xs ys : List Nat}
    (stableNames : StableInside q xs) (sub : xs ⊆ ys) : xs ⊆ step q ys := by
  intro v hv
  refine List.mem_filter.mpr ⟨sub hv,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro removed
  have impossible := removable_under_restriction (q := q) sub hv removed
  rw [stableNames.2 v hv] at impossible
  contradiction

theorem survivors_greatest (q : State) :
    StableInside q (survivors q) ∧ ∀ xs,StableInside q xs → xs ⊆ survivors q := by
  constructor
  · have fixed := survivors_fixed q
    refine ⟨(survivors_sublist q).subset,fun v live => ?_⟩
    have stays : v ∈ step q (survivors q) := fixed.symm ▸ live
    simpa only [Bool.not_eq_true'] using (List.mem_filter.mp stays).2
  · intro xs supported
    have every (n : Nat) : xs ⊆ (step q)^[n] q.1.1 := by
      induction n with
      | zero => exact supported.1
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact stable_subset_step supported ih
    exact every _

theorem survivors_preserved_by_single_deletion {q : State} {xs : List Nat} {v : Nat}
    (sub : survivors q ⊆ xs) (erase : removable (induce q.1 xs,q.2) v = true) :
    survivors q ⊆ xs.filter (· != v) := by
  intro x hx
  refine List.mem_filter.mpr ⟨sub hx,bne_iff_ne.mpr ?_⟩
  rintro rfl
  have still := removable_under_restriction (q := q) sub hx erase
  rw [(survivors_greatest q).1.2 _ hx] at still
  contradiction

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel
