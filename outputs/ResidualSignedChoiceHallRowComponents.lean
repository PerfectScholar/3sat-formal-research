import ResidualSignedChoiceHallCuts

/-! With at most two slots per variable, a Hall obstruction expands to a closed row set. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents

variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype I]

def ClosedRows (options : I → Finset V) (rows : Finset V) : Prop :=
  ∀ i, (∃ v ∈ options i,v ∈ rows) → options i ⊆ rows

def inside (options : I → Finset V) (rows : Finset V) : Finset I :=
  Finset.univ.filter (fun i => options i ⊆ rows)

omit [DecidableEq I] in
theorem mem_inside {options : I → Finset V} {rows : Finset V} {i : I} :
    i ∈ inside options rows ↔ options i ⊆ rows := by simp [inside]

omit [Fintype I] in
theorem closed_of_maximal_deficit {options : I → Finset V} (short : ∀ i,(options i).card ≤ 2)
    {subset : Finset I} (bad : (subset.biUnion options).card < subset.card)
    (maximal : ∀ s : Finset I,(s.biUnion options).card < s.card → s.card ≤ subset.card) :
    ClosedRows options (subset.biUnion options) := by
  intro i touches v neighbor
  by_cases present : i ∈ subset
  · exact Finset.mem_biUnion.mpr ⟨i,present,neighbor⟩
  · obtain ⟨w,belongs,near⟩ := touches
    have overlap : 0 < (options i ∩ subset.biUnion options).card := Finset.card_pos.mpr
      ⟨w,Finset.mem_inter.mpr ⟨belongs,near⟩⟩
    have more : ((options i) \ subset.biUnion options).card ≤ 1 := by
      rw [Finset.card_sdiff,Finset.inter_comm]
      have cap := short i
      omega
    have bound : ((insert i subset).biUnion options).card ≤ (subset.biUnion options).card + 1 := by
      rw [Finset.biUnion_insert,← Finset.card_sdiff_add_card]
      omega
    have bigger : (insert i subset).card = subset.card + 1 := Finset.card_insert_of_notMem present
    have still : ((insert i subset).biUnion options).card < (insert i subset).card := by omega
    have failed := maximal _ still
    omega

theorem closed_hall_iff (options : I → Finset V) (short : ∀ i,(options i).card ≤ 2) :
    (∀ s : Finset I,s.card ≤ (s.biUnion options).card) ↔
      ∀ rows : Finset V,ClosedRows options rows → (inside options rows).card ≤ rows.card := by
  constructor
  · intro hall rows _
    apply (hall (inside options rows)).trans
    apply Finset.card_le_card
    intro v hv
    obtain ⟨i,listed,there⟩ := Finset.mem_biUnion.mp hv
    exact (mem_inside.mp listed) there
  · intro noClosed subset
    by_contra tooSmall
    let badSize (n : Nat) := ∃ s : Finset I,s.card = n ∧ (s.biUnion options).card < s.card
    have given : badSize subset.card := ⟨subset,rfl,Nat.lt_of_not_ge tooSmall⟩
    obtain ⟨s,card,bad⟩ := Nat.findGreatest_spec (Finset.card_le_univ subset) given
    have maximal (t : Finset I) (small : (t.biUnion options).card < t.card) : t.card ≤ s.card := by
      rw [card]
      exact Nat.le_findGreatest (Finset.card_le_univ t) ⟨t,rfl,small⟩
    have rows := noClosed _ (closed_of_maximal_deficit short bad maximal)
    have sub : s ⊆ inside options (s.biUnion options) := by
      intro e used
      exact mem_inside.mpr (fun _ h => Finset.mem_biUnion.mpr ⟨e,used,h⟩)
    exact (Nat.not_le_of_gt bad) ((Finset.card_le_card sub).trans rows)

theorem match_iff_closed_bound (options : I → Finset V) (short : ∀ i,(options i).card ≤ 2) :
    (∃ owner : I → V, Function.Injective owner ∧ ∀ i,owner i ∈ options i) ↔
      ∀ rows : Finset V,ClosedRows options rows → (inside options rows).card ≤ rows.card :=
  (Finset.all_card_le_biUnion_card_iff_exists_injective options).symm.trans (closed_hall_iff options short)

section Connected

variable [Fintype V]

def touch (options : I → Finset V) (v w : V) : Prop := ∃ i,v ∈ options i ∧ w ∈ options i

noncomputable def component (options : I → Finset V) (v : V) : Finset V :=
  open Classical in Finset.univ.filter (fun w => Relation.ReflTransGen (touch options) v w)

omit [DecidableEq I] [DecidableEq V] [Fintype I] in
theorem mem_component {options : I → Finset V} {v w : V} :
    w ∈ component options v ↔ Relation.ReflTransGen (touch options) v w := by simp [component]

omit [DecidableEq I] [DecidableEq V] [Fintype I] in
theorem component_closed (options : I → Finset V) (v : V) : ClosedRows options (component options v) := by
  rintro i ⟨w,available,reached⟩ u used
  exact mem_component.mpr ((mem_component.mp reached).tail ⟨i,available,used⟩)

omit [DecidableEq I] [DecidableEq V] [Fintype I] in
theorem component_subset {options : I → Finset V} {rows : Finset V} (closed : ClosedRows options rows)
    {v : V} (present : v ∈ rows) : component options v ⊆ rows := by
  intro w reached
  have path := mem_component.mp reached
  clear reached
  induction path with
  | refl => exact present
  | tail _ step ih =>
    obtain ⟨i,first,last⟩ := step
    exact closed i ⟨_,first,ih⟩ last

omit [DecidableEq I] [Fintype I] in
theorem closed_difference {options : I → Finset V} {rows : Finset V} (closed : ClosedRows options rows)
    (v : V) : ClosedRows options (rows \ component options v) := by
  rintro i ⟨w,available,reached⟩ u used
  have ⟨insideRows,outsideComponent⟩ := Finset.mem_sdiff.mp reached
  exact Finset.mem_sdiff.mpr ⟨closed i ⟨w,available,insideRows⟩ used,
    fun inComponent => outsideComponent (component_closed _ _ i ⟨u,used,inComponent⟩ available)⟩

private theorem inside_union_component {options : I → Finset V} (nonempty : ∀ i,(options i).Nonempty)
    {rows : Finset V} (closed : ClosedRows options rows) {v : V} (present : v ∈ rows) :
    inside options rows = inside options (component options v) ∪ inside options (rows \ component options v) := by
  ext i
  rw [Finset.mem_union,mem_inside,mem_inside,mem_inside]
  constructor
  · intro holds
    obtain ⟨w,used⟩ := nonempty i
    by_cases hit : w ∈ component options v
    · exact Or.inl (component_closed _ _ i ⟨w,used,hit⟩)
    · exact Or.inr (closed_difference closed v i ⟨w,used,Finset.mem_sdiff.mpr ⟨holds used,hit⟩⟩)
  · rintro (inComponent | inRest)
    · exact inComponent.trans (component_subset closed present)
    · exact inRest.trans (Finset.sdiff_subset)

omit [DecidableEq I] in
private theorem inside_disjoint_component {options : I → Finset V} (nonempty : ∀ i,(options i).Nonempty)
    (rows : Finset V) (v : V) : Disjoint (inside options (component options v))
      (inside options (rows \ component options v)) := by
  rw [Finset.disjoint_left]
  intro i inBoth inRest
  obtain ⟨w,used⟩ := nonempty i
  exact (Finset.mem_sdiff.mp ((mem_inside.mp inRest) used)).2 ((mem_inside.mp inBoth) used)

theorem components_suffice (options : I → Finset V) (nonempty : ∀ i,(options i).Nonempty)
    (localBound : ∀ v,(inside options (component options v)).card ≤ (component options v).card)
    (rows : Finset V) (closed : ClosedRows options rows) : (inside options rows).card ≤ rows.card := by
  generalize size : rows.card = n
  induction n using Nat.strong_induction_on generalizing rows with
  | ind n ih =>
    by_cases vacant : rows = ∅
    · subst rows
      have none : inside options ∅ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i used
        obtain ⟨w,here⟩ := nonempty i
        exact Finset.notMem_empty _ (mem_inside.mp used here)
      simp [none]
    · obtain ⟨v,present⟩ := Finset.nonempty_iff_ne_empty.mpr vacant
      have subset := component_subset closed present
      have positive : 0 < (component options v).card := Finset.card_pos.mpr ⟨v,mem_component.mpr .refl⟩
      have sum := Finset.card_sdiff_add_card_eq_card subset
      have smaller : (rows \ component options v).card < n := by omega
      have remainder := ih _ smaller _ (closed_difference closed v) rfl
      rw [inside_union_component nonempty closed present,
        Finset.card_union_of_disjoint (inside_disjoint_component nonempty rows v)]
      have first := localBound v
      omega

theorem match_iff_components (options : I → Finset V) (short : ∀ i,(options i).card ≤ 2)
    (nonempty : ∀ i,(options i).Nonempty) :
    (∃ owner : I → V, Function.Injective owner ∧ ∀ i,owner i ∈ options i) ↔
      ∀ v,(inside options (component options v)).card ≤ (component options v).card := by
  rw [match_iff_closed_bound options short]
  exact ⟨fun all v => all _ (component_closed options v),fun all rows closed =>
    components_suffice options nonempty all rows closed⟩

end Connected

section Formulas

open Cslib.Logic.PL
open CanonicalResidual.SignedChoice.FixedRows (mem_occurrenceRows)

def slots (f : CNF Nat) (l : Literal Nat) : Finset (RowIndex f) :=
  Finset.univ.filter (fun i => l ∈ f[i.val])

theorem slots_card (f : CNF Nat) (l : Literal Nat) :
    (slots f l).card = AutarkyProfile.occurrences f l := by
  let idx := List.finRange f.length
  let keep (i : RowIndex f) := f[i.val].contains l
  have all : idx.toFinset = Finset.univ := by
    ext i
    simp [idx]
  have distinct : (idx.filter keep).Nodup := (List.nodup_finRange _).filter _
  have exactSlots : slots f l = (idx.filter keep).toFinset := by
    ext i
    simp [slots,keep,idx]
  have copy : (idx.map f.get).filter (fun r => r.contains l) = (idx.filter keep).map f.get := by
    rw [List.filter_map]
    rfl
  rw [List.map_get_finRange] at copy
  rw [exactSlots,List.toFinset_card_of_nodup distinct,AutarkyProfile.occurrences,copy,List.length_map]

def assignedSlots (f : CNF Nat) (a : Nat → Bool) (v : Active f) : Finset (RowIndex f) :=
  slots f (v.val,a v.val)

theorem compatible_iff_slot_injection (f : CNF Nat) (a : Nat → Bool) : Compatible (allPositions f) a ↔
    ∃ owner : Active f → RowIndex f, Function.Injective owner ∧ ∀ v,owner v ∈ assignedSlots f a v := by
  constructor
  · rintro ⟨owner,injective,choices⟩
    change ∀ v : Active f, owner v ∈ CanonicalResidual.SignedChoice.FixedRows.occurrenceRows
      f (List.range f.length) (v.val,a v.val) at choices
    let toIndex (v : Active f) : RowIndex f := ⟨owner v,List.mem_range.mp (mem_occurrenceRows.mp (choices v)).1⟩
    refine ⟨toIndex,fun v w same => injective (congrArg Fin.val same),fun v => ?_⟩
    have hit := (mem_occurrenceRows.mp (choices v)).2
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (toIndex v).isLt] at hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
  · rintro ⟨owner,injective,choices⟩
    refine ⟨fun v => (owner v).val,fun v w same => injective (Fin.ext same),fun v => ?_⟩
    change (owner v).val ∈ CanonicalResidual.SignedChoice.FixedRows.occurrenceRows
      f (List.range f.length) (v.val,a v.val)
    apply mem_occurrenceRows.mpr
    refine ⟨List.mem_range.mpr (owner v).isLt,?_⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (owner v).isLt]
    exact (Finset.mem_filter.mp (choices v)).2

theorem eval_iff_no_isolated_row (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ ∀ i : RowIndex f,∃ v : Active f,i ∈ assignedSlots f a v := by
  constructor
  · intro solved i
    obtain ⟨⟨v,b⟩,used,sign⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp solved _ (List.getElem_mem i.isLt))
    have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,List.getElem_mem i.isLt,b,used⟩)
    refine ⟨⟨v,List.mem_toFinset.mpr live⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simpa only [sign] using used
  · intro joined
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r present
    obtain ⟨index,bound,atIndex⟩ := List.mem_iff_getElem.mp present
    obtain ⟨v,used⟩ := joined ⟨index,bound⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v.val,a v.val),atIndex ▸ (Finset.mem_filter.mp used).2,rfl⟩

theorem slot_components_exact (f : CNF Nat) (a : Nat → Bool)
    (twice : ∀ v ∈ f.distinctVars,∀ b : Bool,AutarkyProfile.occurrences f (v,b) = 2) :
    Compatible (allPositions f) a ↔ ∀ i : RowIndex f,
      let group := component (assignedSlots f a) i
      (inside (assignedSlots f a) group).card ≤ group.card := by
  have size (v : Active f) : (assignedSlots f a v).card = 2 :=
    (slots_card ..).trans (twice v.val (List.mem_toFinset.mp v.property) (a v.val))
  exact (compatible_iff_slot_injection f a).trans (match_iff_components _ (fun v => (size v).le)
    (fun v => Finset.card_pos.mp (by rw [size]; decide)))

theorem satisfiable_iff_row_components {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (twice : ∀ v ∈ f.distinctVars,∀ b : Bool,AutarkyProfile.occurrences f (v,b) = 2) :
    f.Satisfiable ↔ ∃ a : Nat → Bool,
      (∀ i : RowIndex f,∃ v : Active f,i ∈ assignedSlots f a v) ∧
      ∀ i : RowIndex f,let group := component (assignedSlots f a) i
        (inside (assignedSlots f a) group).card ≤ group.card := by
  obtain ⟨m,all,maximal⟩ := matching_uses_all width (fun v hv b => (twice v hv b).ge)
  constructor
  · intro sat
    obtain ⟨a,solved,matching⟩ := global_compatible_of_sat sat maximal all
    exact ⟨a,(eval_iff_no_isolated_row f a).mp solved,(slot_components_exact f a twice).mp matching⟩
  · rintro ⟨a,incident,_⟩
    exact ⟨a,(eval_iff_no_isolated_row f a).mpr incident⟩

end Formulas

end CanonicalResidual.SignedChoice.HallCuts.RowComponents
