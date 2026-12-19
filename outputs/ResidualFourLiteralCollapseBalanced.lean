import ResidualFourLiteralCollapseTemplatePadding
import ResidualFourLiteralCollapseBalancedTable

/-! Balanced private incidences hide the local witness from the one-override frequency profiles. -/
namespace CanonicalResidual.FourLiteralCollapse.Balanced

open Cslib.Logic.PL AutarkyWidth
open DenseLinearPadding (home localName)
open DistinctSupports (support_mem)
open TemplatePadding (names local_inj)

set_option maxHeartbeats 1250000

def template : TemplatePadding.Template where
  table := BalancedTable.table
  value := fun v => (v != 1) && (v != 2)
  linear := BalancedTable.table_linear
  range := BalancedTable.range
  root_extends := BalancedTable.root_extends
  first := fun h => by
    obtain ⟨r,used,width,unique⟩ := BalancedTable.one_witness h
    exact ⟨r,used,width,unique⟩
  twice := BalancedTable.twice_wide

abbrev pad := TemplatePadding.pad template
abbrev gadget := TemplatePadding.gadget template

private theorem occurrences_append (f g : CNF Nat) (l : Literal Nat) :
    AutarkyProfile.occurrences (f ++ g) l = AutarkyProfile.occurrences f l + AutarkyProfile.occurrences g l := by
  simp [AutarkyProfile.occurrences,List.filter_append]

private theorem occurrences_absent (f : CNF Nat) (l : Literal Nat) (no : ∀ r ∈ f,l ∉ r) :
    AutarkyProfile.occurrences f l = 0 := by
  unfold AutarkyProfile.occurrences
  rw [List.filter_eq_nil_iff.mpr (by simpa using no)]
  rfl

private theorem occurs_local (v k : Nat) (bit : Bool) :
    AutarkyProfile.occurrences (gadget v) (localName v k,bit) = AutarkyProfile.occurrences BalancedTable.table (k,bit) := by
  have lookup (r : Row) : (r.relabel (localName v)).contains (localName v k,bit) = r.contains (k,bit) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    constructor
    · intro h
      obtain ⟨⟨w,s⟩,used,eq⟩ := List.mem_map.mp h
      obtain ⟨same,sign⟩ := Prod.mk.inj eq
      exact (local_inj v same) ▸ sign ▸ used
    · exact fun used => List.mem_map_of_mem (f := Prod.map (localName v) id) used
  change AutarkyProfile.occurrences (BalancedTable.table.relabel (localName v)) _ = _
  simp only [AutarkyProfile.occurrences,CNF.relabel,List.filter_map,Function.comp_def,lookup,List.length_map]

theorem private_occurrences {f : CNF Nat} {v k : Nat} (root : v ∈ f.distinctVars)
    (priv : 0 < k) (bound : k < 9) (bit : Bool) : AutarkyProfile.occurrences (pad f) (localName v k,bit) = 2 := by
  let lit : Literal Nat := (localName v k,bit)
  have source : AutarkyProfile.occurrences (f.relabel home) lit = 0 := by
    apply occurrences_absent
    intro r hr hit
    obtain ⟨w,_,eq⟩ := TemplatePadding.root_support hr (support_mem.mpr ⟨lit,hit,rfl⟩)
    change localName v k = home w at eq
    unfold localName home at eq
    omega
  let rest := f.distinctVars.erase v
  have roster : f.distinctVars.Perm (v :: rest) := List.perm_cons_erase root
  have noRoot : v ∉ rest := (List.nodup_cons.mp (roster.nodup_iff.mp (CNF.nodup_distinctVars f))).1
  have other : AutarkyProfile.occurrences (rest.flatMap gadget) lit = 0 := by
    apply occurrences_absent
    intro r hr hit
    obtain ⟨u,hu,used⟩ := List.mem_flatMap.mp hr
    have different : u ≠ v := fun eq => noRoot (eq ▸ hu)
    exact TemplatePadding.different_blocks different (TemplatePadding.gadget_scoped template u r used lit hit)
      (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr bound,rfl⟩)
  have move : AutarkyProfile.occurrences (f.distinctVars.flatMap gadget) lit =
      AutarkyProfile.occurrences ((v :: rest).flatMap gadget) lit := by
    unfold AutarkyProfile.occurrences
    exact ((roster.flatMap_right gadget).filter (fun r : Row => r.contains lit)).length_eq
  change AutarkyProfile.occurrences (f.relabel home ++ f.distinctVars.flatMap gadget) lit = 2
  rw [occurrences_append,source,move,List.flatMap_cons,occurrences_append,other]
  simpa only [Nat.zero_add,Nat.add_zero] using (occurs_local v k bit).trans (BalancedTable.private_count bound bit)

private theorem override_on_block (o : Option Nat) (v : Nat) :
    ∃ a ∈ none :: (List.range 9).map some,
      ∀ k < 9, (a == some k) = (o == some (localName v k)) := by
  by_cases found : ∃ q < 9,o = some (localName v q)
  · obtain ⟨q,hq,rfl⟩ := found
    refine ⟨some q,by simp [hq],fun k _ => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq,(local_inj v).eq_iff]
  · refine ⟨none,by simp,fun k hk => ?_⟩
    have absent : o ≠ some (localName v k) := fun h => found ⟨k,hk,h⟩
    simp [absent]

theorem profile_on_block {f : CNF Nat} {v : Nat} (root : v ∈ f.distinctVars) (o : Option Nat) :
    ∃ a ∈ none :: (List.range 9).map some, ∀ k < 9,
      AutarkyProfile.profile (pad f) o (localName v k) =
        BalancedTable.profile (AutarkyProfile.profile (pad f) o (home v)) a k := by
  obtain ⟨a,ha,same⟩ := override_on_block o v
  refine ⟨a,ha,fun k hk => ?_⟩
  by_cases isRoot : k = 0
  · simp [isRoot,localName,BalancedTable.profile]
  · have privateName : 0 < k := Nat.pos_of_ne_zero isRoot
    have fallback : AutarkyProfile.prefers (pad f) (localName v k) = false := by
      simp [AutarkyProfile.prefers,private_occurrences root privateName hk]
    rw [AutarkyProfile.profile,fallback,← same k hk]
    simp [BalancedTable.profile,isRoot]
    exact Bool.eq_iff_iff.mpr ((Iff.of_eq decide_eq_true_eq).trans beq_iff_eq.symm)

private theorem table_present {k : Nat} (hk : k < 9) : k ∈ BalancedTable.table.vars := by
  have checked : (List.range 9).all (fun w => BalancedTable.table.vars.contains w) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked k (List.mem_range.mpr hk))

private theorem restrict_autarky {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars)
    {a : Nat → Bool} {selected : Finset Nat} (safe : Autarky (pad f) selected a) :
    Autarky BalancedTable.table (BalancedTable.table.vars.toFinset.filter (fun k => localName v k ∈ selected))
      (a ∘ localName v) := by
  intro r used hit
  obtain ⟨l,hl,chosen⟩ := hit
  have present : r.relabel (localName v) ∈ pad f :=
    TemplatePadding.own template hv (List.mem_map_of_mem used)
  obtain ⟨p,hp,yes,paid⟩ := safe _ present
    ⟨(localName v l.1,l.2),List.mem_map_of_mem (f := Prod.map (localName v) id) hl,(Finset.mem_filter.mp chosen).2⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have live : q.1 ∈ BalancedTable.table.vars := CNF.mem_vars.mpr ⟨r,used,q.2,by simpa using hq⟩
  exact ⟨q,hq,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr live,yes⟩,paid⟩

theorem profile_greatest_empty (f : CNF Nat) (o : Option Nat) :
    (AutarkyProfile.greatest (pad f) o).toFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p chosen
  have live := List.mem_toFinset.mp (AutarkyProfile.greatest_within (pad f) o chosen)
  obtain ⟨v,hv,inside⟩ := TemplatePadding.name_owner template live
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp inside
  let chosenLocal := BalancedTable.table.vars.toFinset.filter
    (fun w => localName v w ∈ (AutarkyProfile.greatest (pad f) o).toFinset)
  obtain ⟨a,ha,correspond⟩ := profile_on_block hv o
  have localSafe := restrict_autarky hv (AutarkyProfile.greatest_sound (pad f) o)
  have exactSafe : Autarky BalancedTable.table chosenLocal
      (BalancedTable.profile (AutarkyProfile.profile (pad f) o (home v)) a) := by
    intro r used hit
    obtain ⟨l,hl,inDomain,paid⟩ := localSafe r used hit
    exact ⟨l,hl,inDomain,(correspond l.1 (BalancedTable.range used hl)).symm.trans paid⟩
  have erased := BalancedTable.only_empty ha (Finset.filter_subset _ _) exactSafe
  have marked : k ∈ chosenLocal := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    (table_present (Finset.mem_range.mp hk)),chosen⟩
  exact Finset.notMem_empty k (erased ▸ marked)

theorem uniform_greatest_empty (f : CNF Nat) (b : Bool) : (UniformAutarky.greatest (pad f) b).toFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p chosen
  have live := List.mem_toFinset.mp (UniformAutarky.greatest_within (pad f) b chosen)
  obtain ⟨v,hv,inside⟩ := TemplatePadding.name_owner template live
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp inside
  let chosenLocal := BalancedTable.table.vars.toFinset.filter
    (fun w => localName v w ∈ (UniformAutarky.greatest (pad f) b).toFinset)
  have localSafe := restrict_autarky hv (UniformAutarky.greatest_sound (pad f) b)
  have hit := UniformAutarky.greatest_contains localSafe (Finset.filter_subset _ _)
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (table_present (Finset.mem_range.mp hk)),chosen⟩ : k ∈ chosenLocal)
  simp [BalancedTable.uniform_empty] at hit

theorem profile_fixed (f : CNF Nat) : AutarkyProfile.prepare (pad f) = pad f := by
  have noCandidates : AutarkyProfile.domains (pad f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨o,_,found⟩ := List.mem_flatMap.mp hv
    have present : v ∈ (AutarkyProfile.greatest (pad f) o).toFinset := List.mem_toFinset.mpr found
    exact Finset.notMem_empty v (profile_greatest_empty f o ▸ present)
  have uniform : UniformAutarky.prepare (pad f) = pad f :=
    UniformAutarky.prepare_of_fixed ((UniformAutarky.step_eq_iff_empty ..).mpr (uniform_greatest_empty f true))
      ((UniformAutarky.step_eq_iff_empty ..).mpr (uniform_greatest_empty f false))
  have stepEq : AutarkyProfile.step (pad f) = pad f := by
    simp [AutarkyProfile.step,noCandidates,UniformAutarky.erase,UniformAutarky.touches]
  apply Function.iterate_fixed
  simp [AutarkyProfile.round,stepEq,uniform]

theorem pad_declines {f : CNF Nat} (shape : HornPair.LinearThree f) : pick (pad f) = none :=
  TemplatePadding.pad_declines template shape

end CanonicalResidual.FourLiteralCollapse.Balanced
