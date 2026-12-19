import AffineBatchProjection
import AffineRowConsistency

/-! Lower bound for a defect-reducing batch: representatives of quotient
    fibers give short, individually identifiable differences in the pivot
    space. One more difference than its dimension forces a short original
    dependency. -/

namespace AffineBatchProjection

open AffinePivotDefect Module
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module F₂ V]

/-- A successful batch yields a dependency on at most twice one plus the
    number of independent pivot directions inside the active span. -/
theorem short_dependency_of_batch_drop (H : Submodule F₂ V) (s : Finset V)
    (drops : defect (projectedRows H s) < defect s) :
    ∃ t : Finset V, t ⊆ s ∧
      t.card ≤ 2 * (finrank F₂ (Submodule.span F₂ (s : Set V) ⊓ H : Submodule F₂ V) + 1) ∧
      ¬LinearIndepOn F₂ id (t : Set V) := by
  classical
  let Q := projectedRows H s
  let W : Submodule F₂ V := Submodule.span F₂ (s : Set V) ⊓ H
  have member (q : Q) : ∃ r ∈ s, H.mkQ r = q.val :=
    ((mem_projectedRows H s q.val).mp q.property).2
  let rep (q : Q) := Classical.choose (member q)
  have rep_in (q : Q) : rep q ∈ s := (Classical.choose_spec (member q)).1
  have rep_eq (q : Q) : H.mkQ (rep q) = q.val := (Classical.choose_spec (member q)).2
  have inj : Function.Injective rep := by
    intro v w same
    apply Subtype.ext
    rw [← rep_eq v, ← rep_eq w, same]
  let reps := (Finset.univ : Finset Q).image rep
  have repCard : reps.card = Q.card := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe]
  have repSubset : reps ⊆ s := by
    intro v hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    exact rep_in q
  have enough : finrank F₂ W + 1 ≤ (s \ reps).card := by
    have gap : Q.card + finrank F₂ W < s.card := (defect_drop_iff H s).mp drops
    rw [Finset.card_sdiff_of_subset repSubset, repCard]
    omega
  obtain ⟨lost, lostIn, sizeLost⟩ := Finset.exists_subset_card_eq enough
  let partner (v : V) : V := if h : H.mkQ v ∈ Q then rep ⟨_, h⟩ else 0
  have partner_in (v : V) : partner v ∈ reps ∨ partner v = 0 := by
    by_cases h : H.mkQ v ∈ Q
    · left
      simp only [partner, dite_eq_left h]
      exact Finset.mem_image.mpr ⟨⟨_, h⟩, Finset.mem_univ _, rfl⟩
    · right
      simp only [partner, dite_eq_right h]
  have partner_eq (v : V) (hv : v ∈ s) : H.mkQ (partner v) = H.mkQ v := by
    by_cases h : H.mkQ v ∈ Q
    · simp only [partner, dite_eq_left h]
      exact rep_eq ⟨_, h⟩
    · have zero : H.mkQ v = 0 := by
        by_contra ne
        exact h ((mem_projectedRows H s _).mpr ⟨ne, v, hv, rfl⟩)
      simp only [partner, dite_eq_right h, map_zero, zero]
  have lostMember (v : V) (hv : v ∈ lost) : v ∈ s ∧ v ∉ reps :=
    Finset.mem_sdiff.mp (lostIn hv)
  let t := lost ∪ (lost.image partner).erase 0
  have t_in : t ⊆ s := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact (lostMember v h).1
    · obtain ⟨ne, appears⟩ := Finset.mem_erase.mp h
      obtain ⟨u, _, eq⟩ := Finset.mem_image.mp appears
      exact repSubset (eq ▸ (partner_in u).resolve_right (fun hz => ne (eq.symm.trans hz)))
  have countT : t.card ≤ 2 * (finrank F₂ W + 1) := by
    have h := Finset.card_union_le lost ((lost.image partner).erase 0)
    have h' : ((lost.image partner).erase 0).card ≤ lost.card :=
      (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_image_le
    change t.card ≤ _
    change t.card ≤ lost.card + ((lost.image partner).erase 0).card at h
    omega
  refine ⟨t, t_in, countT, fun independent => ?_⟩
  let correction (v : lost) : W :=
    ⟨v.val - partner v.val, by
      have active := (lostMember v.val v.property).1
      have original : v.val ∈ Submodule.span F₂ (s : Set V) := Submodule.subset_span active
      have other : partner v.val ∈ Submodule.span F₂ (s : Set V) := by
        rcases partner_in v.val with picked | zero
        · exact Submodule.subset_span (repSubset picked)
        · rw [zero]
          exact Submodule.zero_mem _
      refine ⟨Submodule.sub_mem _ original other, (quotient_eq_zero H _).mp ?_⟩
      rw [map_sub, partner_eq v.val active, sub_self]⟩
  have independentCorrections : LinearIndependent F₂ correction := by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff sum i
    have iIn : i.val ∈ t := Finset.mem_union_left _ i.property
    have outside : i.val ∉ Submodule.span F₂ ((t.erase i.val : Finset V) : Set V) := by
      simpa [Finset.coe_erase] using independent.notMem_span iIn
    obtain ⟨separator, atI, zero⟩ := (toggle_iff_outside_span (t.erase i.val) i.val).mpr outside
    have probe (j : lost) : separator (correction j).val = if j = i then 1 else 0 := by
      have otherZero : separator (partner j.val) = 0 := by
        by_cases vanish : partner j.val = 0
        · rw [vanish, map_zero]
        · have inside : partner j.val ∈ t :=
            Finset.mem_union_right _ (Finset.mem_erase.mpr
              ⟨vanish, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩)
          have unequal : partner j.val ≠ i.val := by
            intro eq
            exact (lostMember i.val i.property).2 (eq ▸ (partner_in j.val).resolve_right vanish)
          exact zero _ (Finset.mem_erase.mpr ⟨unequal, inside⟩)
      change separator (j.val - partner j.val) = _
      rw [map_sub, otherZero, sub_zero]
      by_cases equal : j = i
      · subst j
        simp [atI]
      · rw [ite_eq_right equal]
        exact zero _ (Finset.mem_erase.mpr
          ⟨fun he => equal (Subtype.ext he), Finset.mem_union_left _ j.property⟩)
    have applied := congrArg (separator.comp W.subtype) sum
    simp only [map_sum, map_smul, map_zero, LinearMap.comp_apply, Submodule.subtype_apply, probe] at applied
    rw [Finset.sum_eq_single i] at applied
    · simpa using applied
    · intro j _ ne
      simp [ne]
    · simp
  have dimension := independentCorrections.fintype_card_le_finrank
  rw [Fintype.card_coe, sizeLost] at dimension
  omega

/-- A batch budget can be ruled out by independence of all sets of up
    to twice the budget plus two rows. -/
theorem no_batch_drop_below_girth (H : Submodule F₂ V) [Module.Finite F₂ H]
    (s : Finset V) (h : Nat) (dimension : finrank F₂ H ≤ h)
    (shortIndependent : ∀ t : Finset V, t ⊆ s → t.card ≤ 2 * (h + 1) →
      LinearIndepOn F₂ id (t : Set V)) : defect s ≤ defect (projectedRows H s) := by
  by_contra order
  obtain ⟨t, sub, small, dependent⟩ := short_dependency_of_batch_drop H s (by omega)
  have effective : finrank F₂ (Submodule.span F₂ (s : Set V) ⊓ H : Submodule F₂ V) ≤ finrank F₂ H :=
    Submodule.finrank_mono inf_le_right
  exact dependent (shortIndependent t sub (by omega))

/-- If every pivot is an actual row, a successful batch of cardinality
    h exposes a dependency of length at most h+2. -/
theorem short_dependency_of_active_batch_drop (s basis : Finset V) (included : basis ⊆ s)
    (drops : defect (projectedRows (Submodule.span F₂ (basis : Set V)) s) < defect s) :
    ∃ t : Finset V, t ⊆ s ∧ t.card ≤ basis.card + 2 ∧
      ¬LinearIndepOn F₂ id (t : Set V) := by
  classical
  by_cases independent : LinearIndepOn F₂ id (basis : Set V)
  · let H := Submodule.span F₂ (basis : Set V)
    let remainder := s \ basis
    have basisRank : finrank F₂ H = basis.card := finrank_span_finset_eq_card independent
    have contained : H ≤ Submodule.span F₂ (s : Set V) :=
      Submodule.span_mono (fun _ member => included member)
    have compression : (projectedRows H s).card + basis.card < s.card := by
      have bound := (defect_drop_iff H s).mp drops
      rw [inf_eq_right.mpr contained, basisRank] at bound
      exact bound
    have obstruction :
        (∃ u ∈ remainder, u ∈ H) ∨
          (∃ u ∈ remainder, ∃ v ∈ remainder, u ≠ v ∧ H.mkQ u = H.mkQ v) := by
      by_contra neither
      have notZero (u : V) (member : u ∈ remainder) : H.mkQ u ≠ 0 :=
        fun zero => neither (Or.inl ⟨u, member, (quotient_eq_zero H u).mp zero⟩)
      have inj : Set.InjOn H.mkQ (remainder : Set V) := by
        intro u hu v hv eq
        by_contra different
        exact neither (Or.inr ⟨u, hu, v, hv, different, eq⟩)
      have survivors : (projectedRows H s : Finset (V ⧸ H)) = remainder.image H.mkQ := by
        ext q
        constructor
        · intro hq
          obtain ⟨nonzero, u, hu, same⟩ := (mem_projectedRows H s q).mp hq
          have outside : u ∉ basis := fun inBasis =>
            nonzero (same.symm.trans ((quotient_eq_zero H u).mpr (Submodule.subset_span inBasis)))
          exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, outside⟩, same⟩
        · intro hq
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
          exact (mem_projectedRows H s _).mpr ⟨notZero u hu, u, (Finset.mem_sdiff.mp hu).1, rfl⟩
      rw [survivors, Finset.card_image_of_injOn inj] at compression
      have cardBalance := Finset.card_sdiff_of_subset included
      have size := Finset.card_le_card included
      change remainder.card = s.card - basis.card at cardBalance
      omega
    rcases obstruction with ⟨u, hu, within⟩ | ⟨u, hu, v, hv, different, same⟩
    · have ⟨inS, fresh⟩ := Finset.mem_sdiff.mp hu
      refine ⟨insert u basis, Finset.insert_subset_iff.mpr ⟨inS, included⟩, ?_, fun indep => ?_⟩
      · have bound := Finset.card_insert_le u basis
        omega
      · have opened : LinearIndepOn F₂ id (insert u (basis : Set V)) := by
          simpa only [Finset.coe_insert] using indep
        have outside := opened.notMem_span_of_insert fresh
        exact outside (by simpa using within)
    · have ⟨uIn, uFresh⟩ := Finset.mem_sdiff.mp hu
      have ⟨vIn, _⟩ := Finset.mem_sdiff.mp hv
      let extended := insert v basis
      have containedExtended : extended ⊆ s := Finset.insert_subset_iff.mpr ⟨vIn, included⟩
      have fresh : u ∉ extended := fun mem => (Finset.mem_insert.mp mem).elim different uFresh
      have delta : u - v ∈ H := (quotient_eq_zero H _).mp (by rw [map_sub, same, sub_self])
      have inSpan : u ∈ Submodule.span F₂ (extended : Set V) := by
        have put : H ≤ Submodule.span F₂ (extended : Set V) :=
          Submodule.span_mono (fun _ h => Finset.mem_insert_of_mem h)
        have vMember : v ∈ Submodule.span F₂ (extended : Set V) :=
          Submodule.subset_span (Finset.mem_insert_self _ _)
        have restored := (Submodule.span F₂ (extended : Set V)).add_mem (put delta) vMember
        simpa using restored
      refine ⟨insert u extended, Finset.insert_subset_iff.mpr ⟨uIn, containedExtended⟩, ?_, fun indep => ?_⟩
      · have first := Finset.card_insert_le v basis
        have second := Finset.card_insert_le u extended
        change extended.card ≤ basis.card + 1 at first
        omega
      · have opened : LinearIndepOn F₂ id (insert u (extended : Set V)) := by
          simpa only [Finset.coe_insert] using indep
        exact (opened.notMem_span_of_insert fresh) (by simpa using inSpan)
  · exact ⟨basis, included, by omega, independent⟩

end AffineBatchProjection

#print axioms AffineBatchProjection.short_dependency_of_batch_drop
#print axioms AffineBatchProjection.no_batch_drop_below_girth
#print axioms AffineBatchProjection.short_dependency_of_active_batch_drop
