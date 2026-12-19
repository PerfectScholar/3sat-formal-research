import ResidualColourIntervalTileSearch
import ResidualColourLargeGirthTileTrace

namespace CanonicalResidual.ColourApexFold.IntervalTile

open SquareParityPadding (Scoped Loopless original)

structure Tracks (g h : Graph) : Prop where
  names : h.1 ⊆ (LargeGirthPadding.pad g).1
  privateEdges : ∀ a ∈ h.1,∀ b ∈ h.1,ApexLift.bound g ≤ a ∨ ApexLift.bound g ≤ b →
    adjacent h a b = adjacent (LargeGirthPadding.pad g) a b

theorem region_names (g h : Graph) (i : Nat) :
    region h (LargeGirthPadding.offset g i) = (LargeGirthPadding.names g i).filter h.1.contains := by
  rw [LargeGirthPadding.names,List.filter_map]
  rfl

theorem tracked_boundary {g h : Graph} (scope : Scoped g) (track : Tracks g h) {i : Nat}
    (hi : i < g.2.length) {y : Nat} (present : y ∈ boundary h (region h (LargeGirthPadding.offset g i))) :
    y = (original g i).1 ∨ y = (original g i).2 := by
  obtain ⟨hy,noRegion,x,xR,edge⟩ := mem_boundary.mp present
  obtain ⟨hx,lower,upper⟩ := mem_region.mp xR
  let j := x-LargeGirthPadding.offset g i+1
  have privateJ : 0 < j ∧ j < 22 := by dsimp [j]; omega
  have small : j < 23 := by omega
  have imageX : LargeGirthPadding.image g i j = x := by
    rw [LargeGirthPadding.image_private privateJ.1 privateJ.2]
    dsimp [j]
    omega
  have paddingHigh : ApexLift.bound g ≤ x := by
    exact imageX ▸ (LargeGirthPadding.image_high_iff scope hi small).mpr privateJ
  have link := (track.privateEdges x hx y hy (.inl paddingHigh)).symm.trans edge
  obtain ⟨k,hk,a,b,ha,hb,_,aEq,bEq⟩ := LargeGirthPadding.link_cases link
  obtain ⟨rfl,rfl⟩ := LargeGirthPadding.image_high_unique scope hi hk small ha
    (imageX.symm ▸ paddingHigh) (imageX.trans aEq)
  by_cases first : b = 0
  · exact .inl (by simpa [first,LargeGirthPadding.image_zero] using bEq)
  by_cases last : b = 22
  · exact .inr (by simpa [last,LargeGirthPadding.image_last] using bEq)
  · have pos : 0 < b := by omega
    have lt : b < 22 := by omega
    rw [LargeGirthPadding.image_private pos lt] at bEq
    exact (noRegion (mem_region.mpr ⟨hy,by omega,by omega⟩)).elim

theorem tracked_start {g h : Graph} (scope : Scoped g) (loopless : Loopless g) (track : Tracks g h)
    {i : Nat} (hi : i < g.2.length) (live : region h (LargeGirthPadding.offset g i) ≠ []) :
    atStart h (LargeGirthPadding.offset g i) ≠ none := by
  let s := LargeGirthPadding.offset g i
  let r := region h s
  let actual := boundary h r
  let a := (original g i).1
  let b := (original g i).2
  let p : Ports := (if a ∈ actual then some a else none,if b ∈ actual then some b else none)
  have neq : a ≠ b := loopless _ (LargeGirthPadding.original_mem hi)
  have port_mem {x : Nat} : x ∈ ends p ↔ x ∈ actual := by
    have subset (hx : x ∈ actual) : x = a ∨ x = b := tracked_boundary scope track hi hx
    constructor
    · intro listed
      by_cases ha : a ∈ actual <;> by_cases hb : b ∈ actual
      · rcases (show x = a ∨ x = b by simpa [p,ends,ha,hb] using listed) with rfl | rfl <;> assumption
      · have eq : x = a := by simpa [p,ends,ha,hb] using listed
        exact eq.symm ▸ ha
      · have eq : x = b := by simpa [p,ends,ha,hb] using listed
        exact eq.symm ▸ hb
      · simp [p,ends,ha,hb] at listed
    · intro present
      rcases subset present with rfl | rfl <;> simp [p,ends,present]
  have unique : (ends p).Nodup := by
    by_cases ha : a ∈ actual <;> by_cases hb : b ∈ actual <;> simp [p,ends,ha,hb,neq]
  have ⟨aBound,bBound⟩ := LargeGirthPadding.original_bound scope hi
  have offsetHigh : ApexLift.bound g ≤ s := by dsimp [s,LargeGirthPadding.offset]; omega
  have below (y : Nat) (present : y ∈ ends p) : y < s := by
    rcases (tracked_boundary scope track hi (port_mem.mp present)) with eq | eq
    · exact eq.symm ▸ (lt_of_lt_of_le aBound offsetHigh)
    · exact eq.symm ▸ (lt_of_lt_of_le bBound offsetHigh)
  have decode_private {x : Nat} (used : x ∈ r) : code s p x = x-s+1 := by
    have lower := (mem_region.mp used).2.1
    have noA : p.1 ≠ some x := fun eq => (Nat.not_lt_of_ge lower) (below x (by simp [ends,eq]))
    have noB : p.2 ≠ some x := fun eq => (Nat.not_lt_of_ge lower) (below x (by simp [ends,eq]))
    simp [code,noA,noB]
  have coordinate {x : Nat} (present : x ∈ ends p ++ r) :
      x ∈ h.1 ∧ code s p x < 23 ∧ LargeGirthPadding.image g i (code s p x) = x := by
    rcases List.mem_append.mp present with port | inner
    · have real := (mem_boundary.mp (port_mem.mp port)).1
      rcases (tracked_boundary scope track hi (port_mem.mp port)) with rfl | rfl
      · have atA : a ∈ actual := port_mem.mp port
        have asFirst : p.1 = some a := ite_eq_left atA
        rw [code_first asFirst]
        exact ⟨real,by decide,LargeGirthPadding.image_zero g i⟩
      · have atB : b ∈ actual := port_mem.mp port
        have asLast : p.2 = some b := ite_eq_left atB
        rw [code_last unique asLast]
        exact ⟨real,by decide,LargeGirthPadding.image_last g i⟩
    · obtain ⟨present,lower,upper⟩ := mem_region.mp inner
      rw [decode_private inner]
      refine ⟨present,by omega,?_⟩
      rw [LargeGirthPadding.image_private (by omega) (by omega)]
      change s+(x-s+1-1) = x
      omega
  have checked : localMatch h s r p = true := by
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    by_cases touches : r.contains x || r.contains y
    · have high : ApexLift.bound g ≤ x ∨ ApexLift.bound g ≤ y := by
        rcases Bool.or_eq_true_iff.mp touches with first | last
        · exact .inl (offsetHigh.trans (mem_region.mp (List.contains_iff_mem.mp first)).2.1)
        · exact .inr (offsetHigh.trans (mem_region.mp (List.contains_iff_mem.mp last)).2.1)
      obtain ⟨xMem,xSmall,xx⟩ := coordinate hx
      obtain ⟨yMem,ySmall,yy⟩ := coordinate hy
      have agree := track.privateEdges x xMem y yMem high
      have exactAdj := LargeGirthPadding.adjacent_image_exact scope loopless hi xSmall ySmall
      have raw := congrArg₂ (adjacent (LargeGirthPadding.pad g)) xx yy
      have hxy := agree.trans (raw.symm.trans exactAdj)
      simp only [ite_eq_left touches,beq_iff_eq,hxy]
    · exact ite_eq_right touches
  have perm := (List.perm_ext_iff_of_nodup unique ((List.nodup_dedup h.1).filter _)).mpr (fun _ => port_mem)
  exact at_start_complete (valid_of_checks rfl live unique (fun _ => port_mem)
    (List.all_eq_true.mpr fun y used => decide_eq_true (below y used)) checked) perm

theorem tracked_offer_from_private {g h : Graph} (scope : Scoped g) (loopless : Loopless g) (track : Tracks g h)
    {x : Nat} (listed : x ∈ h.1) (high : ApexLift.bound g ≤ x) :
    ∃ t p,locate h = some (t,p) ∧ ApexLift.bound g ≤ t := by
  have notSource : x ∉ g.1 := fun yes => (Nat.not_le_of_gt (ApexLift.below_bound yes)) high
  obtain ⟨i,hi,used⟩ := List.mem_flatMap.mp ((List.mem_append.mp (track.names listed)).resolve_left notSource)
  have iSmall := List.mem_range.mp hi
  have alive : x ∈ region h (LargeGirthPadding.offset g i) := by
    rw [region_names]
    exact List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr listed⟩
  obtain ⟨t,p,found,lower⟩ := locate_at_least (tracked_start scope loopless track iSmall (List.ne_nil_of_mem alive))
  exact ⟨t,p,found,(Nat.le_add_right _ _).trans lower⟩

end CanonicalResidual.ColourApexFold.IntervalTile
