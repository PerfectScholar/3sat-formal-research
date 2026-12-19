import ResidualBoundaryRows

/-! Signed CNF conditioning factors through the components of its shadow. -/
namespace CanonicalResidual.BatchSeparators

def regionalResidual (f : Key) (boundary bits side : Finset Nat) : Key :=
  residual (Components.part f side) boundary bits

private instance (f : Key) (a : Nat → Bool) : Decidable (Holds a f) := by
  unfold Holds
  infer_instance

def legalBoundaryPhases (f : Key) (boundary : Finset Nat) : Finset (Finset Nat) :=
  let internal := boundaryRows f boundary
  boundary.powerset.filter fun bits => Holds (fun v => decide (v ∈ bits)) internal

theorem mem_legalBoundaryPhases {f : Key} {boundary bits : Finset Nat} :
    bits ∈ legalBoundaryPhases f boundary ↔
      bits ∈ boundary.powerset ∧ (∅ : Row) ∉ residual f boundary bits := by
  simp only [legalBoundaryPhases,Finset.mem_filter,no_empty_residual_iff]

private theorem shadowPart_of_part {f : Key} {boundary side : Finset Nat} {r : Row}
    (listed : side ∈ Components.blocks (shadow f boundary)) (present : r ∈ Components.part f side) :
    r.filter (fun l => l.1 ∉ boundary) ∈ Components.part (shadow f boundary) side := by
  obtain ⟨original,l,used,inside⟩ := mem_touched.mp present
  have active := Components.block_within listed inside
  rw [vars_shadow] at active
  exact mem_touched.mpr ⟨Finset.mem_image.mpr ⟨r,original,rfl⟩,l,
    Finset.mem_filter.mpr ⟨used,(Finset.mem_sdiff.mp active).2⟩,inside⟩

theorem region_off_boundary {f : Key} {boundary side : Finset Nat}
    (listed : side ∈ Components.blocks (shadow f boundary)) {v : Nat} (inside : v ∈ side) :
    v ∉ boundary := (Finset.mem_sdiff.mp (vars_shadow _ _ ▸ Components.block_within listed inside)).2

theorem region_row_scope {f : Key} {boundary side : Finset Nat} {r : Row}
    (listed : side ∈ Components.blocks (shadow f boundary)) (present : r ∈ Components.part f side)
    (l : Nat × Bool) (hl : l ∈ r) : l.1 ∈ boundary ∪ side := by
  by_cases fixed : l.1 ∈ boundary
  · exact Finset.mem_union_left _ fixed
  · apply Finset.mem_union_right
    rw [← Components.vars_part listed]
    exact mem_vars.mpr ⟨_,shadowPart_of_part listed present,l.2,Finset.mem_filter.mpr ⟨hl,fixed⟩⟩

theorem region_rows_disjoint {f : Key} {boundary S T : Finset Nat}
    (listedS : S ∈ Components.blocks (shadow f boundary))
    (listedT : T ∈ Components.blocks (shadow f boundary)) (different : S ≠ T) :
    Disjoint (Components.part f S) (Components.part f T) := by
  apply Finset.disjoint_left.mpr
  intro r onS onT
  obtain ⟨_,l,inRow,inS⟩ := mem_touched.mp onS
  have inT := (Finset.mem_union.mp (region_row_scope listedT onT l inRow)).resolve_left
    (region_off_boundary listedS inS)
  exact Finset.disjoint_left.mp (Components.blocks_disjoint (shadow f boundary) listedS listedT different) inS inT

theorem sat_residual_iff_regions (f : Key) (boundary bits : Finset Nat) :
    Sat (residual f boundary bits) ↔ (∅ : Row) ∉ residual f boundary bits ∧
      ∀ S ∈ Components.blocks (shadow f boundary), Sat (regionalResidual f boundary bits S) := by
  constructor
  · rintro ⟨a,model⟩
    refine ⟨(Components.sat_iff _).mp ⟨a,model⟩ |>.1,fun S _ => ⟨a,fun r hr => model r ?_⟩⟩
    exact residual_mono (fun q hq => (mem_touched.mp hq).1) boundary bits hr
  · rintro ⟨noEmpty,models⟩
    apply (Components.sat_iff _).mpr
    refine ⟨noEmpty,?_⟩
    intro T listed
    let f' := residual f boundary bits
    let g := shadow f boundary
    obtain ⟨v,used,equal⟩ := Finset.mem_image.mp listed
    have sub : f' ⊆ g := residual_subset_shadow f boundary bits
    let S := Separator.component g ∅ v
    have present : S ∈ Components.blocks g := Finset.mem_image.mpr ⟨v,active_mono sub used,rfl⟩
    have region : T ⊆ S := equal ▸ component_mono sub used
    obtain ⟨a,model⟩ := models S present
    refine ⟨a,fun q hq => model q ?_⟩
    obtain ⟨inChild,l,hl,inside⟩ := mem_touched.mp hq
    obtain ⟨r,original,separate,rfl⟩ := Phase.mem_restrictPlan.mp inChild
    exact Phase.mem_restrictPlan.mpr
      ⟨r,mem_touched.mpr ⟨original,l,(Finset.mem_filter.mp hl).1,region inside⟩,separate,rfl⟩

theorem sat_iff_legal_regions (f : Key) (boundary : Finset Nat) :
    Sat f ↔ ∃ bits ∈ legalBoundaryPhases f boundary,
      ∀ side ∈ Components.blocks (shadow f boundary), Sat (regionalResidual f boundary bits side) := by
  rw [sat_iff_assignments f boundary]
  constructor
  · rintro ⟨bits,allowed,model⟩
    obtain ⟨noEmpty,regions⟩ := (sat_residual_iff_regions f boundary bits).mp model
    exact ⟨bits,mem_legalBoundaryPhases.mpr ⟨allowed,noEmpty⟩,regions⟩
  · rintro ⟨bits,legal,regions⟩
    obtain ⟨allowed,noEmpty⟩ := mem_legalBoundaryPhases.mp legal
    exact ⟨bits,allowed,(sat_residual_iff_regions f boundary bits).mpr ⟨noEmpty,regions⟩⟩

theorem assignment_phase (a : Nat → Bool) (boundary : Finset Nat) :
    let bits := boundary.filter fun v => a v = true
    Obligation.overwrite (plan boundary bits) a = a := by
  dsimp only
  funext v
  by_cases named : v ∈ boundary
  · apply Obligation.overwrite_lit (plan_consistent _ _) (l := (v,a v)) _ a
    apply mem_plan_iff.mpr
    refine ⟨named,?_⟩
    cases h : a v <;> simp [named,h]
  · simp [Obligation.overwrite,names_plan,named]

theorem exists_private_regional_phase {f : Key} (bad : ¬ Sat f)
    (minimal : ∀ row ∈ f, Sat (f.erase row)) {boundary side : Finset Nat}
    (listed : side ∈ Components.blocks (shadow f boundary)) :
    ∃ bits ∈ legalBoundaryPhases f boundary,
      ¬ Sat (regionalResidual f boundary bits side) ∧
        ∀ other ∈ Components.blocks (shadow f boundary), other ≠ side →
          Sat (regionalResidual f boundary bits other) := by
  obtain ⟨v,hv⟩ := Components.block_nonempty listed
  have active := Components.block_within listed hv
  rw [vars_shadow] at active
  obtain ⟨row,original,sign,lit⟩ := mem_vars.mp (Finset.mem_sdiff.mp active).1
  have inSide : row ∈ Components.part f side := mem_touched.mpr ⟨original,(v,sign),lit,hv⟩
  obtain ⟨a,model⟩ := minimal row original
  let bits := boundary.filter fun v => a v = true
  have overwrite : Obligation.overwrite (plan boundary bits) a = a := assignment_phase a boundary
  have legal : bits ∈ legalBoundaryPhases f boundary := by
    apply mem_legalBoundaryPhases.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (no_empty_residual_iff f boundary bits).mpr ?_⟩
    intro q hq
    obtain ⟨inF,inside⟩ := Finset.mem_filter.mp hq
    have different : q ≠ row := by
      intro same
      subst q
      exact region_off_boundary listed hv (inside (v,sign) lit)
    obtain ⟨l,seen,hit⟩ := model q (Finset.mem_erase.mpr ⟨different,inF⟩)
    have fixed := inside l seen
    refine ⟨l,seen,?_⟩
    simp [bits,fixed,hit]
  have others (other : Finset Nat) (present : other ∈ Components.blocks (shadow f boundary))
      (different : other ≠ side) : Sat (regionalResidual f boundary bits other) := by
    refine ⟨a,(Phase.holds_restrictPlan _ _ a (plan_consistent _ _)).mpr ?_⟩
    rw [overwrite]
    intro q hq
    apply model q
    refine Finset.mem_erase.mpr ⟨?_,(mem_touched.mp hq).1⟩
    intro same
    exact Finset.disjoint_left.mp (region_rows_disjoint present listed different) (same ▸ hq) inSide
  refine ⟨bits,legal,?_,others⟩
  intro allows
  apply bad
  refine (sat_iff_legal_regions f boundary).mpr ⟨bits,legal,fun other present => ?_⟩
  by_cases same : other = side
  · exact same.symm ▸ allows
  · exact others other present same

theorem regions_card_le_legalBoundaryPhases {f : Key} (bad : ¬ Sat f)
    (minimal : ∀ row ∈ f, Sat (f.erase row)) (boundary : Finset Nat) :
    (Components.blocks (shadow f boundary)).card ≤ (legalBoundaryPhases f boundary).card := by
  classical
  choose bits legal veto rest using (fun side (present : side ∈ Components.blocks (shadow f boundary)) =>
    exists_private_regional_phase bad minimal present)
  let pick (side : Finset Nat) := if present : side ∈ Components.blocks (shadow f boundary)
    then bits side present else ∅
  have injective : Set.InjOn pick (↑(Components.blocks (shadow f boundary)) : Set (Finset Nat)) := by
    intro first hFirst second hSecond equal
    change first ∈ Components.blocks (shadow f boundary) at hFirst
    change second ∈ Components.blocks (shadow f boundary) at hSecond
    simp only [pick,dite_eq_left hFirst,dite_eq_left hSecond] at equal
    by_contra different
    apply veto first hFirst
    rw [equal]
    exact rest second hSecond first hFirst different
  rw [← Finset.card_image_of_injOn injective]
  apply Finset.card_le_card
  intro phase present
  obtain ⟨side,listed,rfl⟩ := Finset.mem_image.mp present
  simpa only [pick,dite_eq_left listed] using legal side listed

end CanonicalResidual.BatchSeparators

#print axioms CanonicalResidual.BatchSeparators.sat_residual_iff_regions
#print axioms CanonicalResidual.BatchSeparators.exists_private_regional_phase
#print axioms CanonicalResidual.BatchSeparators.regions_card_le_legalBoundaryPhases
