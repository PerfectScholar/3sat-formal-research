import ResidualCNFParityEliminationSupportForestBasis
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest

set_option maxHeartbeats 2400000

def EdgeFree (E : Finset Edge) : Prop :=
  ∀ labels : Labels, ∃ p : Potential, ∀ e ∈ E, edgeBit p e = labels e

theorem edgeFree_list (E : Finset Edge) : EdgeFree E ↔ Forest E.toList := by
  rw [forest_iff_freeLabels E.nodup_toList]
  simp only [EdgeFree,FreeLabels,Realizes,Finset.mem_toList]

private theorem free_subset {I J : Finset Edge} (free : EdgeFree J) (subset : I ⊆ J) : EdgeFree I := by
  intro labels
  obtain ⟨p,fit⟩ := free labels
  exact ⟨p,fun e he => fit e (subset he)⟩

theorem linked_card_bound {I J : Finset Edge} (free : EdgeFree J)
    (linked : ∀ e ∈ J, Linked I.toList e.1 e.2) : J.card ≤ I.card := by
  classical
  let label (a : (↥J → Bool)) (e : Edge) : Bool := if h : e ∈ J then a ⟨e,h⟩ else false
  let p (a : (↥J → Bool)) := Classical.choose (free (label a))
  have realizes (a : (↥J → Bool)) (e : J) : edgeBit (p a) e = a e := by
    simpa only [label,dite_eq_left e.property] using Classical.choose_spec (free (label a)) e e.property
  let restrict (a : (↥J → Bool)) (e : I) := edgeBit (p a) e
  have inj : Function.Injective restrict := by
    intro a b same
    funext e
    have agree (d : Edge) (hd : d ∈ I.toList) : edgeBit (p a) d = edgeBit (p b) d :=
      congrFun same ⟨d,Finset.mem_toList.mp hd⟩
    exact (realizes a e).symm.trans ((linked_labels_agree agree (linked e e.property)).trans (realizes b e))
  have bound := Fintype.card_le_of_injective restrict inj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

private theorem free_augment {I J : Finset Edge} (freeI : EdgeFree I) (freeJ : EdgeFree J)
    (growth : I.card < J.card) : ∃ e ∈ J, e ∉ I ∧ EdgeFree (insert e I) := by
  classical
  have missing : ∃ e ∈ J, ¬ Linked I.toList e.1 e.2 := by
    by_contra no
    push Not at no
    exact (Nat.not_le_of_lt growth) (linked_card_bound freeJ no)
  obtain ⟨e,he,away⟩ := missing
  refine ⟨e,he,fun h => away (Relation.EqvGen.rel _ _ (Finset.mem_toList.mpr h)),?_⟩
  intro labels
  obtain ⟨p,fit⟩ := freeI labels
  have realizing : Realizes I.toList labels p := fun d hd => fit d (Finset.mem_toList.mp hd)
  obtain ⟨q,done⟩ := add_free_edge away realizing
  exact ⟨q,fun d hd => done d (by simpa only [Finset.mem_insert,List.mem_cons,Finset.mem_toList] using hd)⟩

def forestMatroid : Matroid Edge :=
  (IndepMatroid.ofFinset Set.univ EdgeFree (by intro labels; exact ⟨fun _ => false,by simp⟩)
    (fun _ _ h sub => free_subset h sub) (fun _ _ hi hj lt => free_augment hi hj lt)
    (fun _ _ => Set.subset_univ _)).matroid

theorem forestMatroid_indep (S : Finset Edge) : forestMatroid.Indep (S : Set Edge) ↔ EdgeFree S := by
  rw [forestMatroid,IndepMatroid.matroid_indep_iff]
  apply IndepMatroid.ofFinset_indep

theorem forestMatroid_list {es : List Edge} (nd : es.Nodup) :
    forestMatroid.Indep (es.toFinset : Set Edge) ↔ Forest es := by
  rw [forestMatroid_indep,forest_iff_freeLabels nd]
  simp only [EdgeFree,FreeLabels,Realizes,List.mem_toFinset]

theorem forestMatroid_rank_list {es : List Edge} (nd : es.Nodup) :
    forestMatroid.eRk (es.toFinset : Set Edge) = ((greedyTree es).length : ℕ∞) := by
  let ts := greedyTree es
  have basis := greedyTree_spans nd
  have distinct : ts.Nodup := forest_nodup basis.forest
  have indep := (forestMatroid_list distinct).mpr basis.forest
  have subset : (ts.toFinset : Set Edge) ⊆ (es.toFinset : Set Edge) := by
    intro e he
    exact List.mem_toFinset.mpr (basis.subset.subset (List.mem_toFinset.mp he))
  have maximal : forestMatroid.IsBasis (ts.toFinset : Set Edge) (es.toFinset : Set Edge) := by
    apply indep.isBasis_of_forall_insert subset
    intro e he
    have inside : insert e (ts.toFinset : Set Edge) ⊆ forestMatroid.E := Set.subset_univ _
    apply (Matroid.not_indep_iff inside).mp
    rw [← Finset.coe_insert,forestMatroid_indep]
    intro free
    have link := basis.path e (List.mem_toFinset.mp he.1)
    have notin : e ∉ ts := fun yes => he.2 (List.mem_toFinset.mpr yes)
    obtain ⟨p,fit⟩ := free (unitLabel e)
    exact cycle_blocks_unit notin link ⟨p,fun d hd => fit d (by simpa using hd)⟩
  rw [maximal.eRk_eq_encard,Set.encard_coe_eq_coe_finsetCard,List.toFinset_card_of_nodup distinct]

theorem forestMatroid_eRk (S : Finset Edge) :
    forestMatroid.eRk (S : Set Edge) = ((greedyTree S.toList).length : ℕ∞) := by
  simpa only [Finset.toList_toFinset] using forestMatroid_rank_list S.nodup_toList

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest
