import ResidualChoiceBundlePairClosure
import ResidualChoiceBundleSupportExamples

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure

open ConflictTransversal.ClassRelaxation
open Interface (Cell)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem eleven_row_obstruction_rejected :
    passes (close (Support.normalize (family Support.escapeInput))) = false := by
  rw [Support.fixed_table]
  apply reject_early (n := 2)
  · decide +kernel
  · decide +kernel

private def color (i : Nat) : Color := Sum.inl i

private def slot (i : Nat) (side : Bool) : Bundle :=
  [color i,Sum.inr (i,if side then 1 else 0)]

private def menu (n : Nat) : List Bundle :=
  (List.range n).flatMap (fun i => [slot i false,slot i true])

private def cell (n i : Nat) : Cell := ((i,none),menu n)

def uniform (n : Nat) : Family := (List.range (n+1)).map (cell n)

private theorem in_menu {n : Nat} {b : Bundle} :
    b ∈ menu n ↔ ∃ i < n, ∃ side : Bool, slot i side = b := by
  simp only [menu,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,hi,eq | eq⟩
    · exact ⟨i,hi,false,eq.symm⟩
    · exact ⟨i,hi,true,eq.symm⟩
  · rintro ⟨i,hi,tag,eq⟩
    exact ⟨i,hi,by cases tag <;> simp [eq]⟩

private theorem distinct_slots {i j : Nat} (diff : i ≠ j) (l r : Bool) :
    (slot i l).Disjoint (slot j r) := by
  rw [List.disjoint_left]
  intro x here there
  simp only [slot,List.mem_cons,List.not_mem_nil,or_false,color] at here there
  rcases here with eq | eq <;> rcases there with eq' | eq'
  all_goals simp_all

private theorem same_slot_conflicts (i : Nat) (l r : Bool) : ¬ (slot i l).Disjoint (slot i r) :=
  fun yes => (List.disjoint_left.mp yes) (show color i ∈ slot i l by simp [slot])
    (show color i ∈ slot i r by simp [slot])

private theorem cell_at {n i : Nat} (hi : i < n+1) : cell n i ∈ uniform n :=
  List.mem_map_of_mem (List.mem_range.mpr hi)

private theorem menu_of_cell {n : Nat} {a : Cell} (ha : a ∈ uniform n) : a.2 = menu n := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  rfl

private theorem link_of_slots {n : Nat} {a b : Cell} (ha : a ∈ uniform n) (hb : b ∈ uniform n)
    (ne : a.1 ≠ b.1) {i j : Nat} (hi : i < n) (hj : j < n) (different : i ≠ j) (l r : Bool) :
    ((a.1,slot i l),(b.1,slot j r)) ∈ initial (uniform n) := by
  apply (initial_exact _ _ _).mpr
  refine ⟨⟨a,ha,(offers_exact _ _).mpr ⟨rfl,?_⟩⟩,⟨b,hb,(offers_exact _ _).mpr ⟨rfl,?_⟩⟩,
    ne,distinct_slots different l r⟩
  · rw [menu_of_cell ha]
    exact in_menu.mpr ⟨i,hi,l,rfl⟩
  · rw [menu_of_cell hb]
    exact in_menu.mpr ⟨j,hj,r,rfl⟩

private theorem spare {n : Nat} (width : 3 ≤ n) (i j : Nat) : ∃ k < n, i ≠ k ∧ j ≠ k := by
  by_cases zero : i ≠ 0 ∧ j ≠ 0
  · exact ⟨0,by omega,zero⟩
  by_cases one : i ≠ 1 ∧ j ≠ 1
  · exact ⟨1,by omega,one⟩
  push Not at zero one
  exact ⟨2,by omega,by omega,by omega⟩

private theorem uniform_initial_fixed {n : Nat} (width : 3 ≤ n) :
    prune (uniform n) (initial (uniform n)) = initial (uniform n) := by
  apply List.filter_eq_self.mpr
  rintro ⟨s,t⟩ listed
  obtain ⟨⟨a,ha,hs⟩,⟨b,hb,ht⟩,ne,_⟩ := (initial_exact _ _ _).mp listed
  obtain ⟨as,bs⟩ := (offers_exact _ _).mp hs
  obtain ⟨bt,ct⟩ := (offers_exact _ _).mp ht
  rw [menu_of_cell ha] at bs
  rw [menu_of_cell hb] at ct
  obtain ⟨i,hi,l,eqS⟩ := in_menu.mp bs
  obtain ⟨j,hj,r,eqT⟩ := in_menu.mp ct
  have leftS : (a.1,slot i l) = s := Prod.ext as.symm eqS
  have rightT : (b.1,slot j r) = t := Prod.ext bt.symm eqT
  apply List.all_eq_true.mpr
  intro d hd
  by_cases sameS : d.1 = s.1
  · simp [extendsThrough,sameS]
  by_cases sameT : d.1 = t.1
  · simp [extendsThrough,sameT]
  obtain ⟨k,hk,ik,jk⟩ := spare width i j
  have spareIn : slot k false ∈ d.2 := (menu_of_cell hd).symm ▸ in_menu.mpr ⟨k,hk,false,rfl⟩
  exact (extends_exact _ _ d sameS sameT).mpr ⟨(d.1,slot k false),(offers_exact _ _).mpr ⟨rfl,spareIn⟩,
    leftS ▸ link_of_slots ha hd (by simpa [as] using Ne.symm sameS) hi hk ik l false,
    rightT ▸ link_of_slots hb hd (by simpa [bt] using Ne.symm sameT) hj hk jk r false⟩

private theorem uniform_passes {n : Nat} (width : 3 ≤ n) :
    passes (uniform n,initial (uniform n)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have zero : slot 0 false ∈ a.2 := (menu_of_cell ha).symm ▸ in_menu.mpr ⟨0,by omega,false,rfl⟩
  rw [Bool.and_eq_true]
  refine ⟨?_,List.all_eq_true.mpr (fun b hb => ?_)⟩
  · simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun no => List.not_mem_nil (List.isEmpty_iff.mp no ▸ zero))
  · by_cases same : a.1 = b.1
    · simp [pairLive,same]
    · have one : slot 1 false ∈ b.2 := (menu_of_cell hb).symm ▸ in_menu.mpr ⟨1,by omega,false,rfl⟩
      rw [pairLive,Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨(a.1,slot 0 false),(offers_exact _ _).mpr ⟨rfl,zero⟩,
        List.any_eq_true.mpr ⟨(b.1,slot 1 false),(offers_exact _ _).mpr ⟨rfl,one⟩,
          List.contains_iff_mem.mpr (link_of_slots ha hb same (by omega) (by omega) (by decide) false false)⟩⟩)

theorem uniform_unpacked (n : Nat) : ¬ Packable (uniform n) := by
  classical
  rintro ⟨pick,chosen,apart⟩
  have indices (i : Fin (n+1)) : ∃ k < n, ∃ side : Bool, slot k side = pick (cell n i.val).1 :=
    in_menu.mp (chosen (cell n i.val) (cell_at i.isLt))
  let hub (i : Fin (n+1)) : Fin n := ⟨Classical.choose (indices i),(Classical.choose_spec (indices i)).1⟩
  have specific (i : Fin (n+1)) : ∃ side, slot (hub i).val side = pick (cell n i.val).1 :=
    (Classical.choose_spec (indices i)).2
  have onePerGroup : Function.Injective hub := by
    intro i j eq
    by_contra different
    have groups : (cell n i.val).1 ≠ (cell n j.val).1 :=
      fun same => different (Fin.ext (congrArg Prod.fst same))
    have noOverlap := apart (cell n i.val) (cell_at i.isLt) (cell n j.val) (cell_at j.isLt) groups
    obtain ⟨sideI,eqI⟩ := specific i
    obtain ⟨sideJ,eqJ⟩ := specific j
    rw [← eqI,← eqJ,eq] at noOverlap
    exact same_slot_conflicts _ _ _ noOverlap
  have size := Fintype.card_le_of_injective hub onePerGroup
  simp only [Fintype.card_fin] at size
  omega

theorem uniform_subfamily_packable {n : Nat} {cells : Family}
    (included : cells ⊆ uniform n) (size : cells.length ≤ n) : Packable cells := by
  let keys := cells.map Prod.fst
  let pick (g : Group) := slot (keys.idxOf g) false
  have inKeys (a : Cell) (ha : a ∈ cells) : a.1 ∈ keys := List.mem_map_of_mem ha
  refine ⟨pick,?_,?_⟩
  · intro a ha
    have bound : keys.length ≤ n := by simpa [keys] using size
    rw [menu_of_cell (included ha)]
    exact in_menu.mpr ⟨keys.idxOf a.1,(List.idxOf_lt_length_of_mem (inKeys a ha)).trans_le bound,false,rfl⟩
  · intro a ha b hb different
    exact distinct_slots (fun eq => different ((List.idxOf_inj (inKeys a ha)).mp eq)) false false

theorem pair_closure_passes_uniform_obstruction {n : Nat} (width : 3 ≤ n) :
    close (uniform n) = (uniform n,initial (uniform n)) ∧
      passes (close (uniform n)) = true ∧ ¬ Packable (uniform n) := by
  have fixed : step (uniform n,initial (uniform n)) = (uniform n,initial (uniform n)) :=
    Prod.ext rfl (uniform_initial_fixed width)
  have eq : close (uniform n) = (uniform n,initial (uniform n)) :=
    reduce_eq_fixed (n := 0) rfl fixed (Nat.zero_le _)
  exact ⟨eq,eq.symm ▸ uniform_passes width,uniform_unpacked n⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure
