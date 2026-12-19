import ResidualLinearPacketForestSelection

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect

open Cslib.Logic.PL Cslib.Complexity Cslib.Algorithms.Lean.Matroid

set_option maxHeartbeats 2600000

def bundle (ms : Menus) (S : Finset Nat) : Finset Pick := (pool ms).filter fun p => menuId p ∈ S

def optionRank (S : Finset Pick) : Nat := (greedyTree ((ordered S).map optionEdge).dedup).length

def RankCriterion (ms : Menus) : Prop := ∀ S ⊆ indices ms, S.card ≤ optionRank (bundle ms S)

theorem graphic_rank (S : Finset Pick) : graphic.eRk (S : Set Pick) = (optionRank S : ℕ∞) := by
  rw [graphic,Matroid.eRk_comap]
  have same : ((((ordered S).map optionEdge).dedup.toFinset : Finset Edge) : Set Edge) = optionEdge '' (S : Set Pick) := by
    ext e
    simp [Set.mem_image,List.mem_map]
  rw [← same,forestMatroid_rank_list (List.nodup_dedup _)]
  rfl

theorem partition_rank (S : Finset Pick) :
    partition.eRk (S : Set Pick) = ((S.image menuId).card : ℕ∞) := by
  rw [partition,unitPartitionMatroid_eRk,← Finset.coe_image,Set.encard_coe_eq_coe_finsetCard]

theorem full_bundle_rank {ms : Menus} (nd : (allEdges ms).Nodup) :
    optionRank (bundle ms (indices ms)) = (greedyTree (allEdges ms)).length := by
  have all : (pool ms).filter (fun p => menuId p ∈ indices ms) = pool ms := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [← pool_menu_ids]
    exact Finset.mem_image_of_mem _ hp
  have physical : (pool ms).image optionEdge = (allEdges ms).toFinset := by
    ext e
    rw [← Batch.catalogue_edges]
    simp [pool,edges,optionEdge,List.mem_map]
  have rank := graphic_rank (bundle ms (indices ms))
  rw [graphic,Matroid.eRk_comap,← Finset.coe_image,bundle,all,physical,forestMatroid_rank_list nd] at rank
  rw [bundle,all]
  exact_mod_cast rank.symm

theorem optionRank_mono {S T : Finset Pick} (sub : S ⊆ T) : optionRank S ≤ optionRank T := by
  have h := graphic.eRk_mono (Finset.coe_subset.mpr sub)
  rw [graphic_rank,graphic_rank] at h
  exact_mod_cast h

theorem best_rank_cut (ms : Menus) :
    (best ms).1.card = optionRank (best ms).2 + ((pool ms \ (best ms).2).image menuId).card := by
  have cut := (best_spec ms).2.2
  rw [graphic_rank,partition_rank,← Nat.cast_add] at cut
  exact_mod_cast cut

def deficitMenus (ms : Menus) : Finset Nat := indices ms \ ((pool ms \ (best ms).2).image menuId)

theorem deficitMenus_subset (ms : Menus) : deficitMenus ms ⊆ indices ms := Finset.sdiff_subset

private theorem cut_contains_bundle (ms : Menus) : bundle ms (deficitMenus ms) ⊆ (best ms).2 := by
  classical
  intro p hp
  obtain ⟨cat,missing⟩ := Finset.mem_filter.mp hp
  by_contra notYet
  exact (Finset.mem_sdiff.mp missing).2 (Finset.mem_image_of_mem menuId (Finset.mem_sdiff.mpr ⟨cat,notYet⟩))

private theorem bundle_complement_ids (ms : Menus) (S : Finset Nat) :
    ((pool ms \ bundle ms S).image menuId) = indices ms \ S := by
  ext id
  constructor
  · intro hit
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨cat,absent⟩ := Finset.mem_sdiff.mp hp
    have listed : menuId p ∈ indices ms := by
      rw [← pool_menu_ids]
      exact Finset.mem_image_of_mem _ cat
    exact Finset.mem_sdiff.mpr ⟨listed,fun yes => absent (Finset.mem_filter.mpr ⟨cat,yes⟩)⟩
  · intro hit
    obtain ⟨idx,absent⟩ := Finset.mem_sdiff.mp hit
    rw [← pool_menu_ids] at idx
    obtain ⟨p,cat,rfl⟩ := Finset.mem_image.mp idx
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨cat,fun yes => absent (Finset.mem_filter.mp yes).2⟩)

theorem shortfall_bound {ms : Menus} {S : Finset Nat} (included : S ⊆ indices ms) :
    S.card - optionRank (bundle ms S) ≤ ms.length - (best ms).1.card := by
  have best := (best_spec ms).1
  have bound := best.2.1.card_le_rk_add_rk best.1 (bundle ms S)
  rw [graphic_rank,partition_rank,ENat.toNat_natCast,ENat.toNat_natCast,bundle_complement_ids,
    Finset.card_sdiff_of_subset included,indices,Finset.card_range] at bound
  have size := best_card_le ms
  have incl := Finset.card_le_card included
  rw [indices,Finset.card_range] at incl
  omega

theorem maximum_shortfall (ms : Menus) :
    (deficitMenus ms).card - optionRank (bundle ms (deficitMenus ms)) = ms.length - (best ms).1.card := by
  apply Nat.le_antisymm (shortfall_bound (deficitMenus_subset ms))
  have contained : ((pool ms \ (best ms).2).image menuId) ⊆ indices ms := by
    rw [← pool_menu_ids]
    exact Finset.image_subset_image Finset.sdiff_subset
  have count := Finset.card_sdiff_add_card_eq_card contained
  have full : (indices ms).card = ms.length := Finset.card_range _
  have cut := best_rank_cut ms
  have rank := optionRank_mono (cut_contains_bundle ms)
  change (deficitMenus ms).card + ((pool ms \ (best ms).2).image menuId).card = (indices ms).card at count
  omega

theorem deficit_bound {ms : Menus} (short : (best ms).1.card < ms.length) :
    optionRank (bundle ms (deficitMenus ms)) < (deficitMenus ms).card := by
  have exactCut := maximum_shortfall ms
  omega

private theorem chosen_keys (ms : Menus) (bs : List Bool) :
    ((select ms bs).toFinset.image menuId) = indices ms := by
  ext n
  rw [Finset.mem_image]
  simp only [List.mem_toFinset,← List.mem_map]
  rw [picked_indices,List.zipIdx_map_snd]
  simp [indices,List.mem_range']

theorem rank_necessary {ms : Menus} (found : ForestSelection ms) : RankCriterion ms := by
  rintro S sub
  obtain ⟨bits,tree⟩ := found
  let chosen := (select ms bits).toFinset
  let cut := chosen.filter fun p => menuId p ∈ S
  have nd := forest_nodup tree
  have pickNd := List.Nodup.of_map optionEdge nd
  have img : optionEdge '' (chosen : Set Pick) = ((edges (select ms bits)).toFinset : Set Edge) := by
    ext e
    simp [chosen,edges,optionEdge,Set.mem_image,List.mem_map]
  have indep : graphic.Indep (chosen : Set Pick) := by
    rw [graphic,Matroid.comap_indep_iff,img]
    exact ⟨(forestMatroid_list nd).mpr tree,by
      intro a ha b hb eq
      exact (List.nodup_map_iff_inj_on pickNd).mp nd a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) eq⟩
  have inject : Set.InjOn menuId (chosen : Set Pick) := by
    have ndId : ((select ms bits).map menuId).Nodup := by
      have eq : ((select ms bits).map menuId) = ms.zipIdx.map Prod.snd := by
        simp [select,List.map_map,Function.comp_def,menuId,rowPick]
      rw [eq]
      exact List.nodup_zipIdx_map_snd ms
    intro a ha b hb eq
    exact (List.nodup_map_iff_inj_on pickNd).mp ndId a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) eq
  have ids : cut.image menuId = S := by
    ext v
    constructor
    · rintro seen
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp seen
      exact (Finset.mem_filter.mp hp).2
    · intro hv
      have live := sub hv
      rw [← chosen_keys ms bits] at live
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp live
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hv⟩,rfl⟩
  have cutSub : cut ⊆ chosen := Finset.filter_subset _ _
  have count : cut.card = S.card :=
    (Finset.card_image_of_injOn (inject.mono (Finset.coe_subset.mpr cutSub))).symm.trans (congrArg Finset.card ids)
  have included : cut ⊆ bundle ms S := by
    intro p hp
    obtain ⟨matched,menu⟩ := Finset.mem_filter.mp hp
    have cat := Batch.selected_in_catalogue ms bits (List.mem_toFinset.mp matched)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr cat,menu⟩
  have restriction : graphic.Indep (cut : Set Pick) := indep.subset (Finset.coe_subset.mpr cutSub)
  have size := graphic.eRk_mono (Finset.coe_subset.mpr included)
  rw [restriction.eRk_eq_encard,Set.encard_coe_eq_coe_finsetCard,count,graphic_rank] at size
  exact_mod_cast size

theorem forestSelection_iff_rank (ms : Menus) : ForestSelection ms ↔ RankCriterion ms := by
  constructor
  · exact rank_necessary
  · intro ranks
    apply (best_full_iff ms).mp
    by_contra notFull
    have short : (best ms).1.card < ms.length := lt_of_le_of_ne (best_card_le ms) notFull
    exact (Nat.not_lt_of_ge (ranks _ (deficitMenus_subset ms))) (deficit_bound short)

def attempt (ms : Menus) : Option Bool :=
  if (best ms).1.card = ms.length then some true else none

theorem attempt_exact (ms : Menus) : attempt ms = some true ↔ ForestSelection ms := by
  unfold attempt
  split <;> simp_all [← best_full_iff]

theorem attempt_refusal {ms : Menus} (h : attempt ms = none) :
    deficitMenus ms ⊆ indices ms ∧ optionRank (bundle ms (deficitMenus ms)) < (deficitMenus ms).card := by
  have notFull : (best ms).1.card ≠ ms.length := by intro full; simp [attempt,full] at h
  exact ⟨deficitMenus_subset ms,deficit_bound (lt_of_le_of_ne (best_card_le ms) notFull)⟩

theorem original_negative_deficit (f : CNF Nat) (negative : f ∉ ThreeSAT) :
    let ms := menusFor f
    optionRank (bundle ms (deficitMenus ms)) < (deficitMenus ms).card := by
  let ms := menusFor f
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  have noForest : ¬ ForestSelection ms := by
    intro forest
    obtain ⟨bs,p,fit⟩ := forestSelection_satisfies forest
    exact negative ((learnThreeSAT_exact f).mp ⟨bs,(learn_none nd bs).mpr ⟨p,fit⟩⟩)
  exact deficit_bound (lt_of_le_of_ne (best_card_le ms) (fun full => noForest ((best_full_iff ms).mp full)))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect
