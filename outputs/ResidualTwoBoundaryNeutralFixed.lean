import ResidualTwoBoundaryNeutralGeometry
import ResidualAutarkyProfile

/-! Two exposed roots per block leave the local profile test valid under arbitrary source frequencies. -/
namespace CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding

open Cslib.Logic.PL AutarkyWidth
open CanonicalResidual.FourLiteralCollapse
open DistinctSupports (support support_mem)
open TwoPivotScope (ForeignPair Scoped)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel relabel_linear)

set_option maxHeartbeats 1400000

private theorem gadget_scoped {t : Tag} : ∀ r ∈ gadget t,Scoped (↑(scope t) : Set Nat) r := by
  intro r hr l hl
  exact row_scope hr (support_mem.mpr ⟨l,hl,rfl⟩)

private theorem foreign_of_cards {inside : Finset Nat} {r : Row} (size : 3 ≤ (support r).card)
    (touch : (support r ∩ inside).card ≤ 1) : ForeignPair (↑inside : Set Nat) r := by
  have add := Finset.card_sdiff_add_card_inter (support r) inside
  have many : 1 < (support r \ inside).card := by omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp many
  obtain ⟨p,hp,px⟩ := support_mem.mp (Finset.mem_sdiff.mp hx).1
  obtain ⟨q,hq,qy⟩ := support_mem.mp (Finset.mem_sdiff.mp hy).1
  exact ⟨p,hp,q,hq,by simpa [px] using (Finset.mem_sdiff.mp hx).2,
    by simpa [qy] using (Finset.mem_sdiff.mp hy).2,fun eq => ne (px.symm.trans (eq.trans qy))⟩

private theorem separated {cap : Nat} {f : CNF Nat} (shape : HornPair.LinearThree f)
    {t : Tag} (ht : t ∈ tags cap f) : ∀ r ∈ pad cap f,r ∈ gadget t ∨ ForeignPair (↑(scope t) : Set Nat) r := by
  intro r used
  rcases List.mem_append.mp used with body | extra
  · have size := ((relabel_linear shape source_inj).1 r body).2
    have contain : support r ∩ scope t ⊆ {(ends t).1} := by
      intro x atX
      obtain ⟨onBase,onBlock⟩ := Finset.mem_inter.mp atX
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp body
      rw [support_relabel] at onBase
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp onBase
      exact Finset.mem_singleton.mpr (source_in_scope (tag_legal ht) onBlock)
    exact .inr (foreign_of_cards size.ge (by simpa using Finset.card_le_card contain))
  · obtain ⟨s,hs,inside⟩ := List.mem_flatMap.mp extra
    by_cases same : s = t
    · exact .inl (same ▸ inside)
    · have size := ((relabel_linear BalancedTable.table_linear (place_inj (tag_legal hs))).1 r inside).2
      have contain : support r ∩ scope t ⊆ scope s ∩ scope t := by
        intro x hx
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨row_scope inside a,b⟩
      exact .inr (foreign_of_cards size.ge ((Finset.card_le_card contain).trans (scope_overlap (tag_legal hs) (tag_legal ht) same)))

private theorem first_witness {t : Tag} (legal : Legal t) {p : Nat} (hp : p < 9) :
    ∃ r ∈ TwoPivotScope.step (place t p) (gadget t),
      UniqueWidthFour (TwoPivotScope.step (place t p) (gadget t)) r := by
  obtain ⟨r,hr,w,unique⟩ := BalancedTable.one_witness hp
  unfold gadget
  rw [TwoPivotScope.relabel_step (place_inj legal)]
  refine ⟨r.relabel (place t),List.mem_map_of_mem hr,by simpa [Clause.relabel] using w,?_⟩
  intro s hs same
  obtain ⟨orig,used,rfl⟩ := List.mem_map.mp hs
  rw [support_relabel,support_relabel,Finset.image_inj (place_inj legal)] at same
  rw [unique orig used same]

private theorem twice_witness {t : Tag} (legal : Legal t) {p q : Nat} (hp : p < 9) (hq : q < 9) (different : p ≠ q) :
    ∃ r ∈ TwoPivotScope.step (place t q) (TwoPivotScope.step (place t p) (gadget t)),5 ≤ r.length := by
  obtain ⟨r,used,width⟩ := BalancedTable.twice_wide hp hq different
  unfold gadget
  rw [TwoPivotScope.relabel_step (place_inj legal),TwoPivotScope.relabel_step (place_inj legal)]
  exact ⟨r.relabel (place t),List.mem_map_of_mem used,by simpa [Clause.relabel] using width⟩

theorem paired_wide {cap : Nat} {f : CNF Nat} (shape : HornPair.LinearThree f) {p q : Nat}
    (used : p ∈ (pad cap f).vars) : ∃ r ∈ FourLiteralCollapse.projected (pad cap f) p q,4 ≤ r.length := by
  obtain ⟨t,ht,found⟩ := name_owner used
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp found
  have legal := tag_legal ht
  have clean (r : Row) (hr : r ∈ pad cap f) : r.Nodup := by
    obtain ⟨len,sz⟩ := (pad_linear cap shape).1 r hr
    have counting : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
      rw [List.length_map,len]
      exact sz
    exact (show (r.map Prod.fst).Nodup from Multiset.toFinset_card_eq_card_iff_nodup.mp counting).of_map _
  apply FourLiteralCollapse.Padding.scope_wide (S := (↑(scope t) : Set Nat)) found (own ht) gadget_scoped (separated shape ht) clean
  · simpa only [← eq] using first_witness legal (Finset.mem_range.mp hk)
  · intro qInside different
    obtain ⟨j,hj,hq⟩ := Finset.mem_image.mp qInside
    have apart : k ≠ j := fun same => different (eq.symm.trans (same.symm ▸ hq))
    simpa only [eq,hq] using twice_witness legal (Finset.mem_range.mp hk) (Finset.mem_range.mp hj) apart

theorem paired_fixed {cap : Nat} {f : CNF Nat} (shape : HornPair.LinearThree f) :
    FourLiteralCollapse.pick (pad cap f) = none :=
  FourLiteralCollapse.Padding.declines_of_wide (fun _ _ => paired_wide shape)

private theorem occurrences_append (f g : CNF Nat) (l : Literal Nat) :
    AutarkyProfile.occurrences (f ++ g) l = AutarkyProfile.occurrences f l + AutarkyProfile.occurrences g l := by
  simp [AutarkyProfile.occurrences,List.filter_append]

private theorem occurrences_zero (f : CNF Nat) (l : Literal Nat) (no : ∀ r ∈ f,l ∉ r) :
    AutarkyProfile.occurrences f l = 0 := by
  unfold AutarkyProfile.occurrences
  rw [List.filter_eq_nil_iff.mpr (by simpa using no)]
  rfl

private theorem count_in_gadget {t : Tag} (legal : Legal t) {k : Nat} (hk : k < 9) (b : Bool) :
    AutarkyProfile.occurrences (gadget t) (place t k,b) = 2 := by
  have lookup (r : Row) : (r.relabel (place t)).contains (place t k,b) = r.contains (k,b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    constructor
    · intro h
      obtain ⟨⟨w,s⟩,used,eq⟩ := List.mem_map.mp h
      obtain ⟨same,sign⟩ := Prod.mk.inj eq
      exact (place_inj legal same) ▸ sign ▸ used
    · exact fun used => List.mem_map_of_mem (f := Prod.map (place t) id) used
  unfold gadget
  simpa only [AutarkyProfile.occurrences,CNF.relabel,List.filter_map,Function.comp_def,lookup,List.length_map]
    using BalancedTable.private_count hk b

theorem private_occurrences {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {k : Nat} (hk : k < 9) (free0 : k ≠ 0) (free7 : k ≠ 7) (b : Bool) :
    AutarkyProfile.occurrences (pad cap f) (place t k,b) = 2 := by
  let literal : Literal Nat := (place t k,b)
  have bodyZero : AutarkyProfile.occurrences (f.relabel source) literal = 0 := by
    apply occurrences_zero
    intro r hr hit
    obtain ⟨base,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨v,s⟩,_,eq⟩ := List.mem_map.mp hit
    have name : source v = place t k := congrArg Prod.fst eq
    have residue : source v % 16 = 1 := by unfold source; omega
    rw [name] at residue
    have privateName := private_residue (t := t) free0 free7
    omega
  let rest := (tags cap f).erase t
  have roster : (tags cap f).Perm (t :: rest) := List.perm_cons_erase used
  have absent : t ∉ rest := (List.nodup_cons.mp (roster.nodup_iff.mp (tags_nodup cap f))).1
  have restZero : AutarkyProfile.occurrences (rest.flatMap gadget) literal = 0 := by
    apply occurrences_zero
    intro r hr hit
    obtain ⟨s,hs,inside⟩ := List.mem_flatMap.mp hr
    have owner := private_owner (tag_legal ((List.erase_sublist (a := t) (l := tags cap f)).subset hs)) hk free0 free7
      (row_scope inside (support_mem.mpr ⟨literal,hit,rfl⟩))
    exact absent (owner ▸ hs)
  have move : AutarkyProfile.occurrences ((tags cap f).flatMap gadget) literal =
      AutarkyProfile.occurrences ((t :: rest).flatMap gadget) literal := by
    unfold AutarkyProfile.occurrences
    exact ((roster.flatMap_right gadget).filter (fun r : Row => r.contains literal)).length_eq
  change AutarkyProfile.occurrences (f.relabel source ++ (tags cap f).flatMap gadget) literal = 2
  rw [occurrences_append,bodyZero,move,List.flatMap_cons,occurrences_append,restZero]
  simpa only [Nat.zero_add,Nat.add_zero] using count_in_gadget (tag_legal used) hk b

private theorem override_local {t : Tag} (legal : Legal t) (o : Option Nat) :
    ∃ a ∈ none :: (List.range 9).map some,∀ k < 9, (a == some k) = (o == some (place t k)) := by
  by_cases found : ∃ k < 9, o = some (place t k)
  · obtain ⟨k,hk,rfl⟩ := found
    refine ⟨some k,by simp [hk],fun j _ => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq,(place_inj legal).eq_iff]
  · refine ⟨none,by simp,fun k hk => ?_⟩
    have away : o ≠ some (place t k) := fun h => found ⟨k,hk,h⟩
    simp [away]

theorem profile_on_ports {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f) (o : Option Nat) :
    ∃ a ∈ none :: (List.range 9).map some,∀ k < 9,
      AutarkyProfile.profile (pad cap f) o (place t k) =
        TwoBoundaryNeutral.pairProfile (AutarkyProfile.profile (pad cap f) o (ends t).1)
          (AutarkyProfile.profile (pad cap f) o (ends t).2) a k := by
  obtain ⟨a,ha,agree⟩ := override_local (tag_legal used) o
  refine ⟨a,ha,fun k hk => ?_⟩
  by_cases zero : k = 0
  · simp [zero,place,TwoBoundaryNeutral.pairProfile]
  by_cases seven : k = 7
  · simp [seven,place,TwoBoundaryNeutral.pairProfile]
  have tied : AutarkyProfile.prefers (pad cap f) (place t k) = false := by
    simp [AutarkyProfile.prefers,private_occurrences used hk zero seven]
  rw [AutarkyProfile.profile,tied,← agree k hk]
  simp [TwoBoundaryNeutral.pairProfile,zero,seven]
  exact Bool.eq_iff_iff.mpr ((Iff.of_eq decide_eq_true_eq).trans beq_iff_eq.symm)

private theorem table_active {k : Nat} (hk : k < 9) : k ∈ BalancedTable.table.vars := by
  have check : (List.range 9).all (fun v => BalancedTable.table.vars.contains v) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp check k (List.mem_range.mpr hk))

private theorem pull_from_block {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {chosen : Finset Nat} {value : Nat → Bool} (safe : Autarky (pad cap f) chosen value) :
    Autarky BalancedTable.table (BalancedTable.table.vars.toFinset.filter (fun k => place t k ∈ chosen))
      (value ∘ place t) := by
  intro r hr occupied
  obtain ⟨l,hl,marked⟩ := occupied
  have here : r.relabel (place t) ∈ pad cap f := own used (List.mem_map_of_mem hr)
  obtain ⟨m,hm,inSet,paid⟩ := safe _ here
    ⟨(place t l.1,l.2),List.mem_map_of_mem (f := Prod.map (place t) id) hl,(Finset.mem_filter.mp marked).2⟩
  obtain ⟨base,inc,rfl⟩ := List.mem_map.mp hm
  have occurs : base.1 ∈ BalancedTable.table.vars := CNF.mem_vars.mpr ⟨r,hr,base.2,by simpa using inc⟩
  exact ⟨base,inc,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr occurs,inSet⟩,paid⟩

theorem profile_empty (cap : Nat) (f : CNF Nat) (o : Option Nat) :
    (AutarkyProfile.greatest (pad cap f) o).toFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x picked
  have seen := List.mem_toFinset.mp (AutarkyProfile.greatest_within (pad cap f) o picked)
  obtain ⟨t,ht,scopeMem⟩ := name_owner seen
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp scopeMem
  let chosen := BalancedTable.table.vars.toFinset.filter (fun j => place t j ∈ (AutarkyProfile.greatest (pad cap f) o).toFinset)
  let a := AutarkyProfile.profile (pad cap f) o
  obtain ⟨slot,valid,agree⟩ := profile_on_ports ht o
  have raw := pull_from_block ht (AutarkyProfile.greatest_sound (pad cap f) o)
  have localSafe : Autarky BalancedTable.table chosen (TwoBoundaryNeutral.pairProfile (a (ends t).1) (a (ends t).2) slot) := by
    intro r hr used
    obtain ⟨l,hl,inSet,ok⟩ := raw r hr used
    exact ⟨l,hl,inSet,(agree l.1 (BalancedTable.range hr hl)).symm.trans ok⟩
  have empty : greatestAutarky BalancedTable.table (TwoBoundaryNeutral.pairProfile (a (ends t).1) (a (ends t).2) slot) = ∅ :=
    of_decide_eq_true (List.all_eq_true.mp (TwoBoundaryNeutral.pair_profiles_empty (a (ends t).1) (a (ends t).2)) _ valid)
  have chosenAmong := AutarkyWidth.greatest_contains localSafe (Finset.filter_subset _ _)
    (show k ∈ chosen from Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (table_active (Finset.mem_range.mp hk)),picked⟩)
  rw [empty] at chosenAmong
  exact Finset.notMem_empty _ chosenAmong

theorem uniform_empty (cap : Nat) (f : CNF Nat) (b : Bool) :
    (UniformAutarky.greatest (pad cap f) b).toFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x picked
  have seen := List.mem_toFinset.mp (UniformAutarky.greatest_within (pad cap f) b picked)
  obtain ⟨t,ht,scopeMem⟩ := name_owner seen
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp scopeMem
  let chosen := BalancedTable.table.vars.toFinset.filter (fun j => place t j ∈ (UniformAutarky.greatest (pad cap f) b).toFinset)
  have raw := pull_from_block ht (UniformAutarky.greatest_sound (pad cap f) b)
  have hit := UniformAutarky.greatest_contains raw (Finset.filter_subset _ _)
    (show k ∈ chosen from Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (table_active (Finset.mem_range.mp hk)),picked⟩)
  simp [BalancedTable.uniform_empty] at hit

theorem profile_fixed (cap : Nat) (f : CNF Nat) : AutarkyProfile.prepare (pad cap f) = pad cap f := by
  have noCandidates : AutarkyProfile.domains (pad cap f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨o,_,hit⟩ := List.mem_flatMap.mp hv
    have found : v ∈ (AutarkyProfile.greatest (pad cap f) o).toFinset := List.mem_toFinset.mpr hit
    rw [profile_empty] at found
    exact Finset.notMem_empty v found
  have uniform := UniformAutarky.prepare_of_fixed
    ((UniformAutarky.step_eq_iff_empty ..).mpr (uniform_empty cap f true))
    ((UniformAutarky.step_eq_iff_empty ..).mpr (uniform_empty cap f false))
  have once : AutarkyProfile.step (pad cap f) = pad cap f := by
    simp [AutarkyProfile.step,noCandidates,UniformAutarky.erase,UniformAutarky.touches]
  apply Function.iterate_fixed
  simp [AutarkyProfile.round,once,uniform]

end CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding
