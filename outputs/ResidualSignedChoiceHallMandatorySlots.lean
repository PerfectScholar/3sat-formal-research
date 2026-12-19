import ResidualSignedChoiceHallComponentQuotient

/-! When a sign reaches at most one pending row, matching can also enforce row coverage. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]

def Covers (required : Finset K) (options : I → Finset K) : Prop :=
  ∀ k ∈ required, ∃ i,k ∈ options i

def Filled (required : Finset K) (pick : I → K) : Prop := ∀ k ∈ required, ∃ i,pick i = k

def MandatoryFits (required : Finset K) (options : I → Finset K) (capacity : K → Nat) : Prop :=
  ∃ pick : I → K,(∀ i,pick i ∈ options i) ∧ (∀ k,(load pick k).card ≤ capacity k) ∧ Filled required pick

def SinglePending (required : Finset K) (options : I → Finset K) : Prop :=
  ∀ i,((options i) ∩ required).card ≤ 1

private theorem bump_load {capacity : K → Nat} {pick : I → K} (fit : ∀ k,(load pick k).card ≤ capacity k)
    {k : K} (free : ∀ j,pick j ≠ k) (space : 1 ≤ capacity k) (i : I) :
    ∀ r,(load (Function.update pick i k) r).card ≤ capacity r := by
  intro r
  by_cases same : r = k
  · subst r
    have inclusion : load (Function.update pick i k) k ⊆ {i} := by
      intro j used
      have chooses := (Finset.mem_filter.mp used).2
      by_cases here : j = i
      · exact Finset.mem_singleton.mpr here
      · rw [Function.update_of_ne here] at chooses
        exact (free j chooses).elim
    exact ((Finset.card_le_card inclusion).trans_eq (Finset.card_singleton i)).trans space
  · have inclusion : load (Function.update pick i k) r ⊆ load pick r := by
      intro j used
      have chooses := (Finset.mem_filter.mp used).2
      by_cases here : j = i
      · subst j
        rw [Function.update_self] at chooses
        exact (same chooses.symm).elim
      · rw [Function.update_of_ne here] at chooses
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,chooses⟩
    exact (Finset.card_le_card inclusion).trans (fit r)

omit [Fintype I] in
private theorem reroute_preserves {required done : Finset K} (progress : done ⊆ required)
    {pick : I → K} (prior : Filled done pick) {i : I} (oldOutside : pick i ∉ required) (k : K) :
    Filled (insert k done) (Function.update pick i k) := by
  intro r claimed
  rcases Finset.mem_insert.mp claimed with rfl | remembered
  · exact ⟨i,by simp⟩
  · obtain ⟨j,jAt⟩ := prior r remembered
    have stay : j ≠ i := fun same => oldOutside (same ▸ jAt ▸ progress remembered)
    exact ⟨j,(Function.update_of_ne stay k pick).trans jAt⟩

theorem mandatory_of_fit_and_covered {required : Finset K} {options : I → Finset K} {capacity : K → Nat}
    (thin : SinglePending required options) (available : ∀ k ∈ required,1 ≤ capacity k)
    (fit : Fits options capacity) (covered : Covers required options) : MandatoryFits required options capacity := by
  classical
  have all (done : Finset K) (allowed : done ⊆ required) : MandatoryFits done options capacity := by
    induction done using Finset.induction_on with
    | empty =>
      obtain ⟨pick,legal,counts⟩ := fit
      exact ⟨pick,legal,counts,by simp [Filled]⟩
    | @insert k done absent ih =>
      have earlier : done ⊆ required := fun v seen => allowed (Finset.mem_insert_of_mem seen)
      have current : k ∈ required := allowed (Finset.mem_insert_self _ _)
      obtain ⟨pick,legal,counts,kept⟩ := ih earlier
      by_cases already : ∃ i,pick i = k
      · exact ⟨pick,legal,counts,fun r claimed => (Finset.mem_insert.mp claimed).elim
          (fun same => same.symm ▸ already) (kept r)⟩
      · obtain ⟨i,offer⟩ := covered k current
        have oldOutside : pick i ∉ required := by
          intro both
          have equal := Finset.card_le_one_iff.mp (thin i) (Finset.mem_inter.mpr ⟨legal i,both⟩)
            (Finset.mem_inter.mpr ⟨offer,current⟩)
          exact already ⟨i,equal⟩
        let change := Function.update pick i k
        refine ⟨change,fun e => ?_,bump_load counts (fun j eq => already ⟨j,eq⟩) (available k current) i,
          reroute_preserves earlier kept oldOutside k⟩
        by_cases here : e = i
        · subst e
          simpa [change] using offer
        · simpa [change,Function.update_of_ne here] using legal e
  exact all required (Finset.Subset.refl _)

def alternatives (options : I → Bool → Finset K) (i : I) : Finset K := options i false ∪ options i true

theorem choose_signs_iff_mandatory {required : Finset K} {options : I → Bool → Finset K} {capacity : K → Nat}
    (thin : ∀ i s,((options i s) ∩ required).card ≤ 1) (available : ∀ k ∈ required,1 ≤ capacity k) :
    (∃ signs : I → Bool,Fits (fun i => options i (signs i)) capacity ∧ Covers required (fun i => options i (signs i))) ↔
      MandatoryFits required (alternatives options) capacity := by
  classical
  constructor
  · rintro ⟨signs,fit,covered⟩
    obtain ⟨pick,legal,counts,filled⟩ := mandatory_of_fit_and_covered (fun i => thin i (signs i)) available fit covered
    refine ⟨pick,fun i => ?_,counts,filled⟩
    have known := legal i
    cases h : signs i
    · exact Finset.mem_union.mpr (Or.inl (by simpa [h] using known))
    · exact Finset.mem_union.mpr (Or.inr (by simpa [h] using known))
  · rintro ⟨pick,legal,counts,filled⟩
    let signs (i : I) := decide (pick i ∈ options i true)
    have respects (i : I) : pick i ∈ options i (signs i) := by
      by_cases high : pick i ∈ options i true
      · simp [signs,high]
      · have low := (Finset.mem_union.mp (legal i)).resolve_right high
        simpa [signs,high] using low
    exact ⟨signs,⟨pick,respects,counts⟩,fun k used =>
      let ⟨i,eq⟩ := filled k used; ⟨i,eq ▸ respects i⟩⟩

theorem joint_completion_iff_mandatory {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V]
    {base : A → Finset V} {options : I → Bool → Finset V} {label : V → K}
    (correct : classes base label) (nonempty : ∀ i,(base i).Nonempty)
    (shortBase : ∀ i,(base i).card ≤ 2) (shortExtra : ∀ i s,(options i s).card ≤ 2)
    (thin : ∀ i s,((options i s).image label ∩ (uncovered base).image label).card ≤ 1) :
    (∃ signs : I → Bool,
      (∃ owner : A ⊕ I → V,Function.Injective owner ∧ ∀ e,owner e ∈ joined base (fun i => options i (signs i)) e) ∧
      ∀ v,∃ e,v ∈ joined base (fun i => options i (signs i)) e) ↔
    (∀ k,(inside base (fibre label k)).card ≤ (fibre label k).card) ∧
      MandatoryFits ((uncovered base).image label) (alternatives (fun i s => (options i s).image label)) (room base label) := by
  classical
  have possible := choose_signs_iff_mandatory thin (fun k used => (uncovered_has_one_slot correct nonempty used).ge)
  constructor
  · rintro ⟨signs,matched,all⟩
    obtain ⟨baseValid,fit⟩ := matching_gives_capacity (label := label) matched
    exact ⟨baseValid,possible.mp ⟨signs,fit,(coverage_exact correct).mp all⟩⟩
  · rintro ⟨baseValid,matched⟩
    obtain ⟨signs,fit,all⟩ := possible.mpr matched
    exact ⟨signs,capacity_gives_matching correct nonempty shortBase (fun i => shortExtra i (signs i)) baseValid fit,
      (coverage_exact correct).mpr all⟩

section Padding

variable [Fintype K]

def matchesRequired (required : Finset K) (options : I → Finset K) : Prop :=
  ∃ pick : I → K,Function.Injective pick ∧ (∀ i,pick i ∈ options i) ∧ Filled required pick

abbrev Padding (I K : Type*) [Fintype I] [Fintype K] := Fin (Fintype.card K - Fintype.card I)

def padded (required : Finset K) (options : I → Finset K) : I ⊕ Padding I K → Finset K :=
  Sum.elim options (fun _ => Finset.univ \ required)

omit [DecidableEq I] in
theorem required_matching_iff_padded {required : Finset K} {options : I → Finset K} :
    matchesRequired required options ↔
      ∃ pick : I ⊕ Padding I K → K,Function.Injective pick ∧ ∀ i,pick i ∈ padded required options i := by
  classical
  constructor
  · rintro ⟨pick,inj,legal,covered⟩
    let used := Finset.univ.image pick
    let free := Finset.univ \ used
    have countUsed : used.card = Fintype.card I := by simp [used,Finset.card_image_of_injective _ inj]
    have countFree : Fintype.card (↥free) = Fintype.card K - Fintype.card I := by
      rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ used),Finset.card_univ,countUsed]
    let fill := (Fintype.equivFinOfCardEq countFree).symm
    let choose : I ⊕ Padding I K → K := Sum.elim pick (fun i => (fill i).val)
    have noRequired (i : Padding I K) : (fill i).val ∉ required := by
      intro h
      obtain ⟨j,chosen⟩ := covered _ h
      exact (Finset.mem_sdiff.mp (fill i).property).2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,chosen⟩)
    have distinct : Function.Injective choose := by
      intro v w same
      cases v with
      | inl i =>
        cases w with
        | inl j => exact congrArg Sum.inl (inj same)
        | inr j => exact ((Finset.mem_sdiff.mp (fill j).property).2
            (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,same⟩)).elim
      | inr i =>
        cases w with
        | inl j => exact ((Finset.mem_sdiff.mp (fill i).property).2
            (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,same.symm⟩)).elim
        | inr j => exact congrArg Sum.inr (fill.injective (Subtype.ext same))
    exact ⟨choose,distinct,fun e => Sum.casesOn e legal
      (fun i => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,noRequired i⟩)⟩
  · rintro ⟨pick,inj,legal⟩
    have baseInj : Function.Injective (fun i : I => pick (.inl i)) := fun _ _ h => Sum.inl.inj (inj h)
    have canFit : Fintype.card I ≤ Fintype.card K := Fintype.card_le_of_injective _ baseInj
    have total : Fintype.card (I ⊕ Padding I K) = Fintype.card K := by
      rw [Fintype.card_sum,Fintype.card_fin]
      omega
    have onto := ((Fintype.bijective_iff_injective_and_card pick).mpr ⟨inj,total⟩).2
    refine ⟨fun i => pick (.inl i),baseInj,fun i => legal (.inl i),fun k inRequired => ?_⟩
    obtain ⟨i,same⟩ := onto k
    cases i with
    | inl j => exact ⟨j,same⟩
    | inr j => exact ((Finset.mem_sdiff.mp (legal (.inr j))).2 (same.symm ▸ inRequired)).elim

end Padding

omit [DecidableEq I] in
theorem unit_capacity_iff {required : Finset K} {options : I → Finset K} {capacity : K → Nat}
    (one : ∀ k,capacity k ≤ 1) [Fintype K] :
    MandatoryFits required options capacity ↔
      matchesRequired required (fun i => (options i).filter (fun k => 1 ≤ capacity k)) := by
  constructor
  · rintro ⟨pick,legal,counts,filled⟩
    have assignedAt (i : I) : i ∈ load pick (pick i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    have inj : Function.Injective pick := by
      intro i j same
      have few := (counts (pick i)).trans (one _)
      exact Finset.card_le_one_iff.mp few (assignedAt i) (same.symm ▸ assignedAt j)
    refine ⟨pick,inj,fun i => ?_,filled⟩
    exact Finset.mem_filter.mpr ⟨legal i,(Finset.card_pos.mpr ⟨i,assignedAt i⟩).trans_le (counts _)⟩
  · rintro ⟨pick,inj,legal,filled⟩
    refine ⟨pick,fun i => (Finset.mem_filter.mp (legal i)).1,fun k => ?_,filled⟩
    by_cases active : (load pick k).Nonempty
    · obtain ⟨i,assigned⟩ := active
      have cap : 1 ≤ capacity k := ((Finset.mem_filter.mp assigned).2) ▸ (Finset.mem_filter.mp (legal i)).2
      have few : (load pick k).card ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro j l hj hl
        exact inj ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hl).2.symm)
      exact few.trans cap
    · rw [Finset.not_nonempty_iff_eq_empty.mp active,Finset.card_empty]
      exact Nat.zero_le _

theorem two_pending_breaks_mandatory :
    (∃ signs : Unit → Bool,Fits (fun i : Unit => if signs i then (Finset.univ : Finset Bool) else Finset.univ) (fun _ => 1) ∧
      Covers (Finset.univ : Finset Bool) (fun _ : Unit => Finset.univ)) ∧
      ¬ MandatoryFits Finset.univ (fun _ : Unit => (Finset.univ : Finset Bool)) (fun _ => 1) := by
  constructor
  · refine ⟨fun _ => false,⟨fun _ => false,fun _ => by simp,?_⟩,fun _ _ => ⟨(),Finset.mem_univ _⟩⟩
    intro k
    exact (Finset.card_le_univ _).trans (show Fintype.card Unit ≤ 1 by decide)
  · rintro ⟨pick,_,_,filled⟩
    obtain ⟨⟨⟩,low⟩ := filled false (Finset.mem_univ _)
    obtain ⟨⟨⟩,high⟩ := filled true (Finset.mem_univ _)
    exact Bool.noConfusion (low.symm.trans high)

theorem joint_completion_iff_one_matching {A V : Type*} [Fintype A] [Fintype V] [Fintype K] [DecidableEq V]
    {base : A → Finset V} {options : I → Bool → Finset V} {label : V → K}
    (correct : classes base label) (nonempty : ∀ i,(base i).Nonempty)
    (shortBase : ∀ i,(base i).card ≤ 2) (shortExtra : ∀ i s,(options i s).card ≤ 2)
    (baseValid : ∀ k,(inside base (fibre label k)).card ≤ (fibre label k).card)
    (unitRoom : ∀ k,room base label k ≤ 1)
    (thin : ∀ i s,((options i s).image label ∩ (uncovered base).image label).card ≤ 1) :
    (∃ signs : I → Bool,
      (∃ owner : A ⊕ I → V,Function.Injective owner ∧ ∀ e,owner e ∈ joined base (fun i => options i (signs i)) e) ∧
      ∀ v,∃ e,v ∈ joined base (fun i => options i (signs i)) e) ↔
    matchesRequired ((uncovered base).image label)
      (fun i => (alternatives (fun j s => (options j s).image label) i).filter (fun k => 1 ≤ room base label k)) := by
  rw [joint_completion_iff_mandatory correct nonempty shortBase shortExtra thin,and_iff_right baseValid]
  exact unit_capacity_iff unitRoom

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
