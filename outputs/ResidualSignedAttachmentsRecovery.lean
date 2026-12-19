import ResidualSignedAttachments

/-! The existing uniform autarky scan removes the attachments without knowing their labels. -/
namespace CanonicalResidual.SignedAttachments

open Cslib.Logic.PL
open UniformAutarky (greatest greatest_within greatest_sound greatest_contains mem_erase)

private def markers (g : CNF Nat) : Finset Nat := g.vars.toFinset.filter fun v => v % 6 < 5

private theorem source_occurs {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) :
    sourceName v ∈ (attach f).vars := by
  obtain ⟨c,hc,s,lit⟩ := CNF.mem_vars.mp used
  refine CNF.mem_vars.mpr ⟨c.relabel sourceName, source_row (List.mem_map_of_mem hc), s, ?_⟩
  exact List.mem_map_of_mem lit

private def liftAssigned (f : CNF Nat) (b : Bool) : Finset Nat :=
  (greatest f b).toFinset.image sourceName ∪ markers (attach f)

private theorem lifted_active (f : CNF Nat) (b : Bool) :
    liftAssigned f b ⊆ (attach f).vars.toFinset := by
  intro w hw
  rcases Finset.mem_union.mp hw with base | added
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp base
    exact List.mem_toFinset.mpr (source_occurs (List.mem_toFinset.mp (greatest_within f b hv)))
  · exact (Finset.mem_filter.mp added).1

private theorem lifted_autarky (f : CNF Nat) (b : Bool) :
    AutarkyWidth.Autarky (attach f) (liftAssigned f b) (fun _ => b) := by
  intro r hr touched
  rcases row_cases hr with old | ⟨v,_hv,added⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp old
    obtain ⟨l,hl,allowed⟩ := touched
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    have known : k.1 ∈ (greatest f b).toFinset := by
      rcases Finset.mem_union.mp allowed with core | added
      · obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp core
        exact sourceName_injective eq ▸ hu
      · have low := (Finset.mem_filter.mp added).2
        change sourceName k.1 % 6 < 5 at low
        simp at low
    obtain ⟨j,hj,present,sign⟩ := greatest_sound f b p hp ⟨k,hk,known⟩
    exact ⟨(sourceName j.1,j.2), List.mem_map_of_mem hj,
      Finset.mem_union_left _ (Finset.mem_image_of_mem sourceName present),sign⟩
  · obtain ⟨l,hl,small,sign⟩ := block_marker added b
    have occurs : l.1 ∈ (attach f).vars :=
      CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩
    exact ⟨l,hl,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr occurs,small⟩),
      sign.symm⟩

theorem greatest_source_iff (f : CNF Nat) (b : Bool) {v : Nat} (used : v ∈ f.vars) :
    sourceName v ∈ (greatest (attach f) b).toFinset ↔ v ∈ (greatest f b).toFinset := by
  constructor
  · intro high
    let selected : Finset Nat :=
      f.vars.toFinset.filter (fun u => sourceName u ∈ (greatest (attach f) b).toFinset)
    have safe : AutarkyWidth.Autarky f selected (fun _ => b) := by
      intro r hr touched
      obtain ⟨l,hl,hsel⟩ := touched
      have image : (sourceName l.1,l.2) ∈ r.relabel sourceName := List.mem_map_of_mem hl
      have marked := (Finset.mem_filter.mp hsel).2
      have row := source_row (List.mem_map_of_mem (f := Clause.relabel sourceName) hr)
      obtain ⟨q,hq,hqSel,sign⟩ := greatest_sound (attach f) b _ row ⟨_,image,marked⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      have occurs : k.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,k.2,by simpa using hk⟩
      exact ⟨k,hk,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr occurs,hqSel⟩,sign⟩
    exact greatest_contains safe (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simpa,high⟩)
  · intro low
    exact greatest_contains (lifted_autarky f b) (lifted_active f b)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem sourceName low))

private theorem all_markers (f : CNF Nat) (b : Bool) :
    markers (attach f) ⊆ (greatest (attach f) b).toFinset :=
  fun _ hm => greatest_contains (lifted_autarky f b) (lifted_active f b) (Finset.mem_union_right _ hm)

theorem recover_mem (f : CNF Nat) (b : Bool) (r : Clause Nat) :
    r ∈ UniformAutarky.step (attach f) b ↔ r ∈ (UniformAutarky.step f b).relabel sourceName := by
  constructor
  · intro kept
    obtain ⟨seen,untouched⟩ := mem_erase.mp kept
    rcases row_cases seen with old | ⟨v,_hv,added⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp old
      apply List.mem_map.mpr
      refine ⟨q,mem_erase.mpr ⟨hq,?_⟩,rfl⟩
      intro l hl allowed
      have live : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨q,hq,l.2,by simpa using hl⟩
      exact untouched (sourceName l.1,l.2) (List.mem_map_of_mem hl)
        ((greatest_source_iff f b live).mpr allowed)
    · obtain ⟨l,hl,small,_⟩ := block_marker added b
      have live : l.1 ∈ (attach f).vars := CNF.mem_vars.mpr ⟨r,seen,l.2,by simpa using hl⟩
      exact (untouched l hl (all_markers f b (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr live,small⟩))).elim
  · intro kept
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp kept
    obtain ⟨present,untouched⟩ := mem_erase.mp hq
    apply mem_erase.mpr
    refine ⟨source_row (List.mem_map_of_mem present),?_⟩
    intro l hl allowed
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    have live : k.1 ∈ f.vars := CNF.mem_vars.mpr ⟨q,present,k.2,by simpa using hk⟩
    exact untouched k hk ((greatest_source_iff f b live).mp allowed)

theorem recover_perm (f : CNF Nat) (b : Bool) :
    (UniformAutarky.step (attach f) b).Perm ((UniformAutarky.step f b).relabel sourceName).dedup := by
  apply List.perm_of_nodup_nodup_toFinset_eq
    ((attach_nodup f).sublist (UniformAutarky.step_sublist (attach f) b)) (List.nodup_dedup _)
  ext r
  simp only [List.mem_toFinset, List.mem_dedup, recover_mem]

end CanonicalResidual.SignedAttachments

#print axioms CanonicalResidual.SignedAttachments.greatest_source_iff
#print axioms CanonicalResidual.SignedAttachments.recover_perm
