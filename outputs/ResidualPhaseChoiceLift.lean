import ResidualPhaseChoiceHellyExact

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly

open ChoicePair (Domain Choice State Unique offer allowed options others)

def Selects (s : State) (w : Nat → BinaryAffine.Lit) : Prop :=
  (∀ d ∈ s.1, w d.2 ∈ d.1) ∧
  ∀ d ∈ s.1, ∀ e ∈ s.1, d.2 ≠ e.2 → allowed s.2 (offer d (w d.2)) (offer e (w e.2)) = true

def Witness (s : State) (r : Domain) (w : Nat → BinaryAffine.Lit) : Prop :=
  ∃ z ∈ r.1, ∀ d ∈ others s.1 r, allowed s.2 (offer r z) (offer d (w d.2)) = true

def ExtensionExact (s : State) (r : Domain) : Prop :=
  ∀ w, Selects (project s r) w →
    ∃ original, Selects s original ∧ ∀ d ∈ others s.1 r, original d.2 = w d.2

theorem extension_iff_witness {s : State} {r : Domain} (unique : Unique s) (live : r ∈ s.1)
    {w : Nat → BinaryAffine.Lit} (after : Selects (project s r) w) :
    (∃ original, Selects s original ∧ ∀ d ∈ others s.1 r, original d.2 = w d.2) ↔ Witness s r w := by
  have old {d : Domain} (hd : d ∈ others s.1 r) : d ∈ s.1 ∧ d.2 ≠ r.2 := by
    simpa only [bne_iff_ne] using List.mem_filter.mp hd
  have still {d : Domain} (hd : d ∈ s.1) (different : d.2 ≠ r.2) : d ∈ others s.1 r :=
    List.mem_filter.mpr ⟨hd,bne_iff_ne.mpr different⟩
  have saved {d : Domain} (hd : d ∈ others s.1 r) :
      ChoicePair.restrict s.2 r d ∈ (project s r).1 := List.mem_map_of_mem hd
  constructor
  · rintro ⟨a,holds,agrees⟩
    refine ⟨a r.2,holds.1 _ live,fun d hd => ?_⟩
    rw [← agrees d hd]
    exact holds.2 r live d (old hd).1 (Ne.symm (old hd).2)
  · rintro ⟨z,hz,usable⟩
    let a := Function.update w r.2 z
    have atR : a r.2 = z := by simp [a]
    have atOther (d : Domain) (h : d.2 ≠ r.2) : a d.2 = w d.2 := Function.update_of_ne h _ _
    refine ⟨a,⟨?_,?_⟩,fun d hd => atOther d (old hd).2⟩
    · intro d hd
      by_cases same : d.2 = r.2
      · have eq := ChoicePair.eq_of_id unique hd live same
        simpa only [eq,atR] using hz
      · rw [atOther d same]
        exact (List.mem_filter.mp (after.1 _ (saved (still hd same)))).1
    · intro d hd e he diff
      by_cases first : d.2 = r.2
      · have eq := ChoicePair.eq_of_id unique hd live first
        subst d
        rw [atR,atOther e (Ne.symm diff)]
        exact usable _ (still he (Ne.symm diff))
      · by_cases second : e.2 = r.2
        · have eq := ChoicePair.eq_of_id unique he live second
          subst e
          rw [atOther d diff,atR,ChoicePair.allowed_symm]
          exact usable _ (still hd diff)
        · rw [atOther d first,atOther e second]
          have pair := after.2 (ChoicePair.restrict s.2 r d) (saved (still hd first))
            (ChoicePair.restrict s.2 r e) (saved (still he second)) diff
          exact ChoicePair.allowed_sublist (constrain_sublist s.2 r) pair

theorem selected_triple_iff {s : State} {r : Domain} (width : r.1.length ≤ 3) (nonempty : r.1 ≠ [])
    (w : Nat → BinaryAffine.Lit) :
    ¬ Witness s r w ↔ ∃ d ∈ others s.1 r, ∃ e ∈ others s.1 r, ∃ f ∈ others s.1 r,
      commonThree s.2 r (offer d (w d.2)) (offer e (w e.2)) (offer f (w f.2)) = false := by
  classical
  constructor
  · intro none
    by_contra noTriple
    apply none
    exact common_of_triples (query := others s.1 r) width nonempty
      (fun z d => allowed s.2 (offer r z) (offer d (w d.2))) (by
        intro d hd e he f hf
        have pass : commonThree s.2 r (offer d (w d.2)) (offer e (w e.2)) (offer f (w f.2)) = true :=
          Bool.eq_true_of_not_eq_false (fun miss => noTriple ⟨d,hd,e,he,f,hf,miss⟩)
        obtain ⟨z,hz,all⟩ := List.any_eq_true.mp pass
        simp only [Bool.and_eq_true] at all
        exact ⟨z,hz,all.1.1,all.1.2,all.2⟩)
  · rintro ⟨d,hd,e,he,f,hf,miss⟩ ⟨z,hz,all⟩
    have pass : commonThree s.2 r (offer d (w d.2)) (offer e (w e.2)) (offer f (w f.2)) = true :=
      List.any_eq_true.mpr ⟨z,hz,by simp [all d hd,all e he,all f hf]⟩
    exact Bool.false_ne_true (miss.symm.trans pass)

/-- Exactness fails precisely when a complete residual selection realizes an obstruction triple. -/
theorem extension_exact_iff_no_reachable_triple {s : State} {r : Domain} (unique : Unique s)
    (live : r ∈ s.1) (width : r.1.length ≤ 3) (nonempty : r.1 ≠ []) :
    ExtensionExact s r ↔ ¬ ∃ w, Selects (project s r) w ∧
      ∃ d ∈ others s.1 r, ∃ e ∈ others s.1 r, ∃ f ∈ others s.1 r,
        commonThree s.2 r (offer d (w d.2)) (offer e (w e.2)) (offer f (w f.2)) = false := by
  classical
  constructor
  · rintro exact_ ⟨w,hw,bad⟩
    exact ((selected_triple_iff width nonempty w).mpr bad)
      ((extension_iff_witness unique live hw).mp (exact_ w hw))
  · intro no w hw
    apply (extension_iff_witness unique live hw).mpr
    by_contra fails
    exact no ⟨w,hw,(selected_triple_iff width nonempty w).mp fails⟩

end CanonicalResidual.ProjectionWidth.ChoiceHelly

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.extension_exact_iff_no_reachable_triple
