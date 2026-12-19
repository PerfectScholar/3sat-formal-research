import ResidualLinearPacketForestMatroid
import ResidualLinearPacketCyclePairSimpleNative
import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Konig
import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Solver
import Mathlib.Data.Finset.Sort

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect

open Cslib.Algorithms.Lean.Matroid

set_option maxHeartbeats 3100000

def menuId (p : Pick) : Nat := p.1.1
def optionEdge (p : Pick) : Edge := p.2.1

def pool (ms : Menus) : Finset Pick := (Batch.catalogue ms).toFinset
def indices (ms : Menus) : Finset Nat := Finset.range ms.length

def graphic : Matroid Pick := forestMatroid.comap optionEdge
def partition : Matroid Pick := unitPartitionMatroid menuId

private def code (p : Pick) : Nat :=
  Nat.pair (Nat.pair p.1.1 p.1.2.toNat) (Nat.pair (edgeId p.2.1) p.2.2.toNat)

private theorem code_injective : Function.Injective code := by
  intro p q eq
  obtain ⟨i,g⟩ := Nat.pair_eq_pair.mp eq
  obtain ⟨id,choose⟩ := Nat.pair_eq_pair.mp i
  obtain ⟨indexed,label⟩ := Nat.pair_eq_pair.mp g
  have selectBit : p.1.2 = q.1.2 := by cases a : p.1.2 <;> cases b : q.1.2 <;> simp_all
  have sign : p.2.2 = q.2.2 := by cases a : p.2.2 <;> cases b : q.2.2 <;> simp_all
  have edge : p.2.1 = q.2.1 := Prod.ext (Nat.pair_eq_pair.mp indexed).1 (Nat.pair_eq_pair.mp indexed).2
  exact Prod.ext (Prod.ext id selectBit) (Prod.ext edge sign)

private def order (p q : Pick) : Prop := code p ≤ code q

private instance : DecidableRel order := fun _ _ => inferInstanceAs (Decidable (_ ≤ _))
private instance : IsTrans Pick order := ⟨fun _ _ _ => Nat.le_trans⟩
private instance : Std.Antisymm order := ⟨fun _ _ h k => code_injective (Nat.le_antisymm h k)⟩
private instance : Std.Total order := ⟨fun _ _ => Nat.le_total _ _⟩

def ordered (s : Finset Pick) : List Pick := s.sort order

@[simp] theorem mem_ordered {s : Finset Pick} {p : Pick} : p ∈ ordered s ↔ p ∈ s := Finset.mem_sort _

theorem ordered_nodup (s : Finset Pick) : (ordered s).Nodup := Finset.sort_nodup _ _

def graphicCheck (s : Finset Pick) : Bool :=
  let es := (ordered s).map optionEdge
  decide es.Nodup && forestCheck es

def partitionCheck (s : Finset Pick) : Bool := decide ((ordered s).map menuId).Nodup

theorem graphicCheck_exact (s : Finset Pick) : graphicCheck s = true ↔ graphic.Indep (s : Set Pick) := by
  rw [graphic,Matroid.comap_indep_iff]
  have image : ((((ordered s).map optionEdge).toFinset : Finset Edge) : Set Edge) = optionEdge '' (s : Set Pick) := by
    ext e
    simp [Set.mem_image,List.mem_map]
  have distinct : ((ordered s).map optionEdge).Nodup ↔ Set.InjOn optionEdge (s : Set Pick) := by
    rw [List.nodup_map_iff_inj_on (ordered_nodup s)]
    simp only [Set.InjOn,Finset.mem_coe,mem_ordered]
  simp only [graphicCheck,Bool.and_eq_true,decide_eq_true_eq,← image,← distinct]
  exact ⟨fun h => ⟨(forestMatroid_list h.1).mpr ((forestCheck_exact h.1).mp h.2),h.1⟩,
    fun h => ⟨h.2,(forestCheck_exact h.2).mpr ((forestMatroid_list h.2).mp h.1)⟩⟩

theorem partitionCheck_exact (s : Finset Pick) : partitionCheck s = true ↔ partition.Indep (s : Set Pick) := by
  simp only [partitionCheck,decide_eq_true_eq,partition,unitPartitionMatroid_indep_iff,
    List.nodup_map_iff_inj_on (ordered_nodup s),Set.InjOn,mem_ordered,Finset.mem_coe]

def best (ms : Menus) : Finset Pick × Finset Pick :=
  maxCommonIndep graphicCheck partitionCheck (Batch.catalogue ms)

theorem best_spec (ms : Menus) :
    IsMaxCommonIndep graphic partition (pool ms) (best ms).1 ∧ (best ms).2 ⊆ pool ms ∧
      ((best ms).1.card : ℕ∞) = graphic.eRk ((best ms).2 : Set Pick) +
        partition.eRk ((pool ms \ (best ms).2 : Finset Pick) : Set Pick) :=
  maxCommonIndep_spec graphicCheck_exact partitionCheck_exact _

theorem pool_menu_ids (ms : Menus) : (pool ms).image menuId = indices ms := by
  unfold indices
  apply Finset.ext
  intro i
  rw [Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact Batch.catalogue_index (List.mem_toFinset.mp hp)
  · intro hi
    have lt : i < ms.length := hi
    let m := ms[i]
    have present : (m,i) ∈ ms.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
    have seen : rowPick (fun _ => false) (m,i) ∈ Batch.catalogue ms :=
      List.mem_flatMap.mpr ⟨_,present,List.mem_cons_self⟩
    exact ⟨_,List.mem_toFinset.mpr seen,rfl⟩

def ForestSelection (ms : Menus) : Prop := ∃ bs, Forest (edges (select ms bs))

theorem picked_indices (ms : Menus) (bs : List Bool) :
    ((select ms bs).map menuId) = ms.zipIdx.map Prod.snd := by
  simp [select,List.map_map,Function.comp_def,menuId,rowPick]

private theorem selected_indep {ms : Menus} {bs : List Bool} (tree : Forest (edges (select ms bs))) :
    IsCommonIndep graphic partition (select ms bs).toFinset := by
  let es := edges (select ms bs)
  let X := (select ms bs).toFinset
  have nd : es.Nodup := forest_nodup tree
  have image : optionEdge '' (X : Set Pick) = (es.toFinset : Set Edge) := by
    ext e
    simp [X,es,edges,optionEdge,Set.mem_image,List.mem_map]
  have pickNd := List.Nodup.of_map optionEdge nd
  have inj : Set.InjOn optionEdge (X : Set Pick) := by
    intro a ha b hb eq
    exact (List.nodup_map_iff_inj_on pickNd).mp nd a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) eq
  have fill : graphic.Indep (X : Set Pick) := by
    rw [graphic,Matroid.comap_indep_iff,image]
    exact ⟨(forestMatroid_list nd).mpr tree,inj⟩
  have separated : ((select ms bs).map menuId).Nodup := by
    rw [picked_indices]
    exact List.nodup_zipIdx_map_snd ms
  exact ⟨fill,unitPartitionMatroid_indep_iff.mpr (by
    intro a ha b hb eq
    exact (List.nodup_map_iff_inj_on pickNd).mp separated a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) eq)⟩

private theorem full_to_selection {ms : Menus} {S : Finset Pick} (sub : S ⊆ pool ms)
    (indep : IsCommonIndep graphic partition S) (full : S.card = ms.length) : ForestSelection ms := by
  classical
  let wanted (v : Nat) := if h : ∃ p ∈ S, menuId p = v then (Classical.choose h).1.2 else false
  let bits := (List.range ms.length).map wanted
  have inject : Set.InjOn menuId (S : Set Pick) := unitPartitionMatroid_indep_iff.mp indep.indep_right
  have inSelection (p : Pick) (hp : p ∈ S) : p ∈ select ms bits := by
    have cat := List.mem_toFinset.mp (sub hp)
    have hi := Batch.catalogue_index cat
    have present : ∃ q ∈ S, menuId q = menuId p := ⟨p,hp,rfl⟩
    have cert := Classical.choose_spec present
    have eq := inject cert.1 hp cert.2
    apply (Batch.selected_iff cat).mpr
    have bt : bitAt bits p.1.1 = wanted (menuId p) := by simp [bits,bitAt,hi,menuId]
    rw [bt,show wanted (menuId p) = p.1.2 by unfold wanted; rw [dite_eq_left present,eq]]
  have equal : S = (select ms bits).toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun p hp => List.mem_toFinset.mpr (inSelection p hp)) ?_
    rw [full]
    exact (List.toFinset_card_le _).trans (by simp [select])
  have actual : Set.InjOn optionEdge (S : Set Pick) := (Matroid.comap_indep_iff.mp indep.indep_left).2
  have pickNd : (select ms bits).Nodup := by
    apply List.Nodup.of_map menuId
    rw [picked_indices]
    exact List.nodup_zipIdx_map_snd ms
  have edgeNd : (edges (select ms bits)).Nodup := by
    apply (List.nodup_map_iff_inj_on pickNd).mpr
    intro p hp q hq eq
    exact actual (equal ▸ List.mem_toFinset.mpr hp) (equal ▸ List.mem_toFinset.mpr hq) eq
  have image : optionEdge '' (S : Set Pick) = ((edges (select ms bits)).toFinset : Set Edge) := by
    rw [equal]
    ext e
    simp [edges,optionEdge,Set.mem_image,List.mem_map]
  refine ⟨bits,(forestMatroid_list edgeNd).mp ?_⟩
  rw [← image]
  exact (Matroid.comap_indep_iff.mp indep.indep_left).1

theorem best_card_le (ms : Menus) : (best ms).1.card ≤ ms.length := by
  have h := (best_spec ms).1
  have inject : Set.InjOn menuId ((best ms).1 : Set Pick) := unitPartitionMatroid_indep_iff.mp h.2.1.indep_right
  have sub : ((best ms).1.image menuId) ⊆ indices ms := by
    rw [← pool_menu_ids]
    exact Finset.image_subset_image h.1
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inject,indices,Finset.card_range] at count
  exact count

theorem best_full_iff (ms : Menus) : (best ms).1.card = ms.length ↔ ForestSelection ms := by
  constructor
  · intro h
    have known := (best_spec ms).1
    exact full_to_selection known.1 known.2.1 h
  · rintro ⟨bits,tree⟩
    have known := (best_spec ms).1
    have selected := selected_indep tree
    have subset : (select ms bits).toFinset ⊆ pool ms := by
      intro p hp
      exact List.mem_toFinset.mpr (Batch.selected_in_catalogue ms bits (List.mem_toFinset.mp hp))
    have bound := known.2.2 _ subset selected
    have nd := List.Nodup.of_map optionEdge (forest_nodup tree)
    rw [List.toFinset_card_of_nodup nd,show (select ms bits).length = ms.length by simp [select]] at bound
    exact Nat.le_antisymm (best_card_le ms) bound

theorem forestSelection_satisfies {ms : Menus} (h : ForestSelection ms) : ∃ bs p, Fits (select ms bs) p := by
  obtain ⟨bs,forest⟩ := h
  let ps := select ms bs
  have nd := forest_nodup forest
  obtain ⟨p,fit⟩ := forest_realizes forest (fun e => profile ps (Fundamental.key e))
  exact ⟨bs,p,fun q hq => (fit _ (List.mem_map_of_mem hq)).trans (key_picked nd hq)⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect
