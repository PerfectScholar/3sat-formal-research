import ResidualPairClauseCycleImage

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1900000

def frame (e : Edge) : Nat := e.1/8

def physical (s : Slot) : Edge := s.2.1

def regionEdges (es : List Edge) (i : Nat) : List Edge := es.filter fun e => frame e == i

private theorem var_mem {ss : List Slot} {l : L} {s : Slot} (hs : s ∈ ss) (hl : s.1 = some l) :
    l.1 ∈ menuVars ss := List.mem_dedup.mpr (List.mem_map_of_mem (mem_labels.mpr ⟨s,hs,hl⟩))

theorem slot_present {bs : List ClauseBlock} (nd : (labels (slots bs)).Nodup) {s : Slot} (hs : s ∈ slots bs) :
    physical s ∈ allEdges (menus bs) := by
  cases val : s.1 with
  | none =>
    obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp hs
    have stamped := List.mk_mem_zipIdx_iff_getElem?.mpr pos
    have placed : (s.2,impossible i) ∈ fixedMenus (slots bs) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨stamped,by simp [val]⟩)
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_right _ placed,List.mem_cons_self⟩
  | some l =>
    have found := alternative_eq nd hs val
    have placed : variableMenu (slots bs) l.1 ∈ menus bs :=
      List.mem_append_left _ (List.mem_map_of_mem (var_mem hs val))
    refine List.mem_flatMap.mpr ⟨_,placed,?_⟩
    obtain ⟨v,k⟩ := l
    cases k <;> simp [variableMenu,found,physical]

theorem alternative_origin (ss : List Slot) (l : L) :
    (∃ s ∈ ss,s.1 = some l ∧ alternative ss l = s.2) ∨ alternative ss l = loose l := by
  unfold alternative
  cases h : ss.find? (fun s => s.1 == some l) with
  | none => exact Or.inr rfl
  | some s => exact Or.inl ⟨s,List.mem_of_find?_eq_some h,
      beq_iff_eq.mp (List.find?_some (p := fun (v : Slot) => v.1 == some l) h),rfl⟩

theorem every_edge_origin {bs : List ClauseBlock} {e : Edge} (he : e ∈ allEdges (menus bs)) :
    (∃ s ∈ slots bs, e = physical s) ∨ (∃ i, e = (impossible i).1) ∨ ∃ l, e = (loose l).1 := by
  obtain ⟨m,hm,listed⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases List.mem_append.mp hm with placed | fixed
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp placed
    have kind (k : Bool) (eq : e = (alternative (slots bs) (v,k)).1) :
        (∃ s ∈ slots bs, e = physical s) ∨ (∃ i, e = (impossible i).1) ∨ ∃ l, e = (loose l).1 := by
      rcases alternative_origin (slots bs) (v,k) with ⟨s,hs,_,h⟩ | h
      · exact Or.inl ⟨s,hs,eq.trans (congrArg Prod.fst h)⟩
      · exact Or.inr (Or.inr ⟨(v,k),eq.trans (congrArg Prod.fst h)⟩)
    rcases listed with h | h
    · exact kind true h
    · exact kind false h
  · obtain ⟨⟨s,i⟩,here,rfl⟩ := List.mem_map.mp fixed
    have hseen := List.fst_mem_of_mem_zipIdx (List.mem_filter.mp here).1
    rcases listed with eq | eq
    · exact Or.inl ⟨s,hseen,eq⟩
    · exact Or.inr (Or.inl ⟨i,eq⟩)

theorem frame_impossible (i : Nat) : frame (impossible i).1 = 3*i+1 := vertex_region _ (by decide)

theorem frame_loose (l : L) : frame (loose l).1 = 3*labelKey l+2 := vertex_region _ (by decide)

theorem edge_in_region {bs : List ClauseBlock} (nd : (labels (slots bs)).Nodup)
    {b : ClauseBlock} {i : Nat} (atIdx : (b,i) ∈ bs.zipIdx) (e : Edge) :
    e ∈ regionEdges (allEdges (menus bs)) (blockRegion i) ↔ e ∈ (localSlots b i).map physical := by
  constructor
  · intro seen
    obtain ⟨inMenu,eq⟩ := List.mem_filter.mp seen
    have near : frame e = 3*i := beq_iff_eq.mp eq
    rcases every_edge_origin inMenu with ⟨s,hs,rfl⟩ | ⟨k,rfl⟩ | ⟨l,rfl⟩
    · obtain ⟨⟨c,j⟩,hj,hs⟩ := List.mem_flatMap.mp hs
      have atFrame : frame (physical s) = 3*j := (local_region hs).1
      have sameIdx : i = j := by omega
      subst j
      have sameBlock := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hj).symm.trans
        (List.mk_mem_zipIdx_iff_getElem?.mp atIdx))
      subst c
      exact List.mem_map_of_mem hs
    · rw [frame_impossible] at near
      omega
    · rw [frame_loose] at near
      omega
  · intro seen
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp seen
    exact List.mem_filter.mpr ⟨slot_present nd (List.mem_flatMap.mpr ⟨(b,i),atIdx,hs⟩),
      beq_iff_eq.mpr (local_region hs).1⟩

theorem edge_has_single_frame {bs : List ClauseBlock} {e : Edge} (he : e ∈ allEdges (menus bs)) :
    e.1/8 = e.2/8 := by
  rcases every_edge_origin he with ⟨s,hs,rfl⟩ | ⟨i,rfl⟩ | ⟨l,rfl⟩
  · obtain ⟨⟨b,k⟩,_,here⟩ := List.mem_flatMap.mp hs
    have near := local_region here
    exact near.1.trans near.2.symm
  · rfl
  · rfl

theorem other_frames_are_loops {bs : List ClauseBlock} {e : Edge} (he : e ∈ allEdges (menus bs))
    (away : frame e % 3 ≠ 0) : e.1 = e.2 := by
  rcases every_edge_origin he with ⟨s,hs,rfl⟩ | ⟨i,rfl⟩ | ⟨l,rfl⟩
  · obtain ⟨⟨b,k⟩,_,here⟩ := List.mem_flatMap.mp hs
    have near : frame (physical s) = 3*k := (local_region here).1
    exact (away (by simp [near])).elim
  · rfl
  · rfl

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph
