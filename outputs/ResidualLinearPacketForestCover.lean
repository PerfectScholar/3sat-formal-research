import ResidualLinearPacketForestDeficit

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private theorem bundle_card {ms : Menus} {S : Finset Nat} (inside : S ⊆ indices ms) :
    (bundle ms S).card = S.card * 2 := by
  let set := bundle ms S
  have unique : Set.InjOn (fun p : Pick => p.1) (set : Set Pick) := by
    intro p hp q hq eq
    exact Batch.catalogue_determined (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
      (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1) eq
  have shapes : set.image (fun p : Pick => p.1) = S ×ˢ (Finset.univ : Finset Bool) := by
    ext stamp
    constructor
    · rintro hit
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hit
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).2,Finset.mem_univ _⟩
    · rintro hit
      obtain ⟨v,b⟩ := stamp
      have hv : v ∈ S := (Finset.mem_product.mp hit).1
      have lt : v < ms.length := Finset.mem_range.mp (inside hv)
      let m := ms[v]
      have known : (m,v) ∈ ms.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
      have choice : rowPick (fun _ => b) (m,v) ∈ Batch.catalogue ms := by
        apply List.mem_flatMap.mpr
        refine ⟨_,known,?_⟩
        cases b <;> simp
      exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr choice,hv⟩,rfl⟩
  rw [← Finset.card_image_of_injOn unique,shapes,Finset.card_product,Finset.card_univ,Fintype.card_bool]

private theorem edge_universe_bound {es left right : List Edge} (forestL : Forest left) (forestR : Forest right)
    (covered : es ⊆ left ++ right) {T : Finset Edge} (sub : T ⊆ es.toFinset) :
    T.card ≤ 2 * (forestMatroid.eRk (T : Set Edge)).toNat := by
  classical
  let first := T ∩ left.toFinset
  let second := T \ left.toFinset
  have subL : first ⊆ left.toFinset := Finset.inter_subset_right
  have subR : second ⊆ right.toFinset := by
    intro e he
    obtain ⟨available,away⟩ := Finset.mem_sdiff.mp he
    rcases List.mem_append.mp (covered (List.mem_toFinset.mp (sub available))) with belongs | belongs
    · exact (away (List.mem_toFinset.mpr belongs)).elim
    · exact List.mem_toFinset.mpr belongs
  have rankA : first.card ≤ (forestMatroid.eRk (T : Set Edge)).toNat := by
    have indep := ((forestMatroid_list (forest_nodup forestL)).mpr forestL).subset (Finset.coe_subset.mpr subL)
    have upper := forestMatroid.eRk_mono (Finset.coe_subset.mpr (Finset.inter_subset_left : first ⊆ T))
    rw [indep.eRk_eq_encard,Set.encard_coe_eq_coe_finsetCard,forestMatroid_eRk] at upper
    rw [forestMatroid_eRk,ENat.toNat_natCast]
    exact_mod_cast upper
  have rankB : second.card ≤ (forestMatroid.eRk (T : Set Edge)).toNat := by
    have indep := ((forestMatroid_list (forest_nodup forestR)).mpr forestR).subset (Finset.coe_subset.mpr subR)
    have upper := forestMatroid.eRk_mono (Finset.coe_subset.mpr (Finset.sdiff_subset : second ⊆ T))
    rw [indep.eRk_eq_encard,Set.encard_coe_eq_coe_finsetCard,forestMatroid_eRk] at upper
    rw [forestMatroid_eRk,ENat.toNat_natCast]
    exact_mod_cast upper
  have total : second.card + first.card = T.card := Finset.card_sdiff_add_card_inter _ _
  omega

theorem two_forests_suffice {ms : Menus} (distinct : (allEdges ms).Nodup) {left right : List Edge}
    (forestL : Forest left) (forestR : Forest right) (covered : allEdges ms ⊆ left ++ right) : ForestSelection ms := by
  apply (forestSelection_iff_rank ms).mpr
  intro S inside
  let part := bundle ms S
  let onEdges := part.image optionEdge
  have inPool : part ⊆ pool ms := Finset.filter_subset _ _
  have nd : (edges (Batch.catalogue ms)).Nodup := by simpa [Batch.catalogue_edges] using distinct
  have pickNd := List.Nodup.of_map optionEdge nd
  have inject : Set.InjOn optionEdge (part : Set Pick) := by
    intro p hp q hq same
    exact (List.nodup_map_iff_inj_on pickNd).mp nd p (List.mem_toFinset.mp (inPool hp))
      q (List.mem_toFinset.mp (inPool hq)) same
  have sub : onEdges ⊆ (allEdges ms).toFinset := by
    rintro e he
    obtain ⟨p,live,rfl⟩ := Finset.mem_image.mp he
    rw [← Batch.catalogue_edges]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp (inPool live)))
  have bound := edge_universe_bound forestL forestR covered sub
  have size : onEdges.card = S.card * 2 := (Finset.card_image_of_injOn inject).trans (bundle_card inside)
  have eRank : forestMatroid.eRk (onEdges : Set Edge) = (optionRank part : ℕ∞) := by
    have h := graphic_rank part
    rwa [graphic,Matroid.eRk_comap,← Finset.coe_image] at h
  rw [eRank,ENat.toNat_natCast,size] at bound
  change S.card ≤ optionRank part
  omega

def outsideForest (es : List Edge) : List Edge := es.filter fun e => !(greedyTree es).contains e

def twoForestCheck (es : List Edge) : Bool := decide es.Nodup && forestCheck (outsideForest es)

theorem twoForestCheck_sound {ms : Menus} (yes : twoForestCheck (allEdges ms) = true) : ForestSelection ms := by
  obtain ⟨u,other⟩ := Bool.and_eq_true_iff.mp yes
  have nd := of_decide_eq_true u
  have span := greedyTree_spans nd
  have forest := (forestCheck_exact (nd.filter _)).mp other
  apply two_forests_suffice nd span.forest forest
  intro e he
  by_cases kept : e ∈ greedyTree (allEdges ms)
  · exact List.mem_append_left _ kept
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨he,by simpa using kept⟩)

private abbrev E := encPair encNat encNat
private abbrev ES := encList E

theorem outsideForest_poly : ComputableInPolyTime outsideForest ES ES := by
  have tree := greedyTree_poly.comp (fst ES E)
  have absent := bool_not.comp (contains tree (snd ES E))
  exact filterWithInput (test := fun (es : List Edge) e => !(greedyTree es).contains e) id' absent

theorem twoForestCheck_poly : ComputableInPolyTime twoForestCheck ES encBool :=
  bool_and' (Batch.nodup_poly E) (forestCheck_poly.comp outsideForest_poly)

def coverAttempt (ms : Menus) : Option Bool := if twoForestCheck (allEdges ms) then some true else none

theorem coverAttempt_poly : ComputableInPolyTime coverAttempt PairBatch.encPairMenus (encOption encBool) :=
  (twoForestCheck_poly.comp Batch.allEdges_poly).ite (const (some true)) (const none)

theorem coverAttempt_sound {ms : Menus} {v : Bool} (h : coverAttempt ms = some v) :
    v = true ∧ ∃ bits p, Fits (select ms bits) p := by
  unfold coverAttempt at h
  split at h
  · next pass => exact ⟨(Option.some.inj h).symm,forestSelection_satisfies (twoForestCheck_sound pass)⟩
  · cases h

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect
