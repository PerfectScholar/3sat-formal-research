import ResidualFanoOverlapEqualPairRecovery

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair.Recovery

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open EqualPair.Controls (siteAt outside source)

set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

theorem catalog_sorted {f : CNF Nat} {s : Site} (used : s ∈ catalog f) :
    s.1.1 < s.1.2.1 ∧ s.1.2.1 < s.1.2.2 ∧ s.1.2.2 < s.2.1 := by
  obtain ⟨seed,hseed,hsite⟩ := List.mem_flatMap.mp used
  obtain ⟨member,last⟩ := List.mem_filter.mp hsite
  have aligned : s.1 = seed := (mem_group.mp member).1
  have increasing : increasingSeed seed = true := (List.mem_filter.mp hseed).2
  rw [← aligned] at increasing
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp increasing
  exact ⟨of_decide_eq_true a,of_decide_eq_true b,of_decide_eq_true last⟩

private theorem relocate {n : Nat} {extra : CNF Nat} (binary : LocalBinary.Binary extra)
    {i a b c v : Nat}
    (seen : ((a,b),c) ∈ index (GlobalCut.recover (source n extra)))
    (inRow : v ∈ [a,b,c]) (nonzero : v ≠ 0) (inI : slot i v) :
    ((a,b),c) ∈ index (rowsAt (siteAt i)) := by
  obtain ⟨j,_,hj⟩ := (recover_index_mem binary).mp seen
  obtain ⟨sa,sb,sc⟩ := entry_slots hj
  have inJ : slot j v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inRow
    rcases inRow with rfl | rfl | rfl <;> assumption
  rw [slot_unique inI inJ nonzero]
  exact hj

private theorem base_catalog : catalog (source 1 []) = [siteAt 0] := by decide +kernel

private theorem base_recovery : GlobalCut.recover (source 1 []) = rowsAt (siteAt 0) := by
  decide +kernel

private theorem catalog_from_block {n : Nat} {extra : CNF Nat} (binary : LocalBinary.Binary extra)
    {s : Site} (used : s ∈ catalog (source n extra)) : s ∈ Controls.sites n := by
  obtain ⟨⟨a,b,c⟩,d,u,v,w⟩ := s
  obtain ⟨hab,hbc,hcd⟩ := catalog_sorted used
  change a < b at hab
  change b < c at hbc
  change c < d at hcd
  have tag (e : Entry) (part : e ∈ requirements ((a,b,c),d,u,v,w)) :
      e ∈ index (GlobalCut.recover (source n extra)) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (catalog_checked used) e part)
  have ab := tag ((a,b),u) (by simp [requirements])
  obtain ⟨i,hi,ab⟩ := (recover_index_mem binary).mp ab
  obtain ⟨aI,bI,uI⟩ := entry_slots ab
  have bc := relocate binary (tag ((b,c),w) (by simp [requirements])) (v := b)
    (by simp) (by omega) bI
  obtain ⟨_,cI,wI⟩ := entry_slots bc
  have bd := relocate binary (tag ((b,d),v) (by simp [requirements])) (v := b)
    (by simp) (by omega) bI
  obtain ⟨_,dI,vI⟩ := entry_slots bd
  have ac := relocate binary (tag ((a,c),v) (by simp [requirements])) (v := c)
    (by simp) (by omega) cI
  have ad := relocate binary (tag ((a,d),w) (by simp [requirements])) (v := d)
    (by simp) (by omega) dI
  have uc := relocate binary (tag ((u,c),d) (by simp [requirements])) (v := c)
    (by simp) (by omega) cI
  let lowered := mapSite (lower i) ((a,b,c),d,u,v,w)
  have localValid : valid (index (rowsAt (siteAt 0)),lowered) = true := by
    apply List.all_eq_true.mpr
    intro e seen
    change e ∈ requirements (mapSite (lower i) ((a,b,c),d,u,v,w)) at seen
    rw [requirements_renaming] at seen
    obtain ⟨entry,part,rfl⟩ := List.mem_map.mp seen
    have block : entry ∈ index (rowsAt (siteAt i)) := by
      simp only [requirements,List.mem_cons,List.not_mem_nil,or_false] at part
      rcases part with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact List.contains_iff_mem.mpr (lower_entry i block)
  have ordered : increasingSeed lowered.1 = true := by
    simp only [increasingSeed,Bool.and_eq_true]
    exact ⟨decide_eq_true (lower_lt aI bI hab),decide_eq_true (lower_lt bI cI hbc)⟩
  have localSite : lowered ∈ catalog (source 1 []) :=
    catalog_complete ordered (lower_lt cI dI hcd) (by rwa [base_recovery])
  rw [base_catalog] at localSite
  have decoded := List.mem_singleton.mp localSite
  have back : mapSite (lift i) lowered = ((a,b,c),d,u,v,w) := by
    simp [lowered,mapSite,lift_lower aI,lift_lower bI,lift_lower cI,lift_lower dI,
      lift_lower uI,lift_lower vI,lift_lower wI]
  have same : siteAt i = ((a,b,c),d,u,v,w) :=
    (site_renaming i).trans ((congrArg (mapSite (lift i)) decoded).symm.trans back)
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,same⟩

private theorem base_valid : valid (index (rowsAt (siteAt 0)),siteAt 0) = true := by decide +kernel

private theorem block_in_catalog {n i : Nat} {extra : CNF Nat} (binary : LocalBinary.Binary extra)
    (hi : i < n) : siteAt i ∈ catalog (source n extra) := by
  apply catalog_complete
  · change (decide (0 < 8*i+1) && decide (8*i+1 < 8*i+2)) = true
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  · change 8*i+2 < 8*i+3
    omega
  · apply List.all_eq_true.mpr
    intro e seen
    rw [site_renaming i,requirements_renaming] at seen
    obtain ⟨entry,part,rfl⟩ := List.mem_map.mp seen
    have original : entry ∈ index (rowsAt (siteAt 0)) :=
      List.contains_iff_mem.mp (List.all_eq_true.mp base_valid entry part)
    apply List.contains_iff_mem.mpr
    apply (recover_index_mem binary).mpr
    refine ⟨i,hi,?_⟩
    rw [index_block_renaming]
    exact List.mem_map_of_mem original

theorem catalog_mem {n : Nat} {extra : CNF Nat} (binary : LocalBinary.Binary extra) {s : Site} :
    s ∈ catalog (source n extra) ↔ s ∈ Controls.sites n := by
  refine ⟨catalog_from_block binary,?_⟩
  intro used
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  exact block_in_catalog binary (List.mem_range.mp hi)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair.Recovery
