import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchorsBinaryNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsConnected

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires

open SignedSharing (Form Triple Source rowHolds)
open Merge (Edges)

def ends (r : Triple) : List Nat := [r.2.1,r.2.2]

def tailOf (r : Triple) (v : Nat) : Option Nat :=
  if r.2.1 = v then some r.2.2 else if r.2.2 = v then some r.2.1 else none

theorem tailOf_exact (r : Triple) (v w : Nat) :
    tailOf r v = some w ↔ (r.2.1 = v ∧ r.2.2 = w) ∨ (r.2.2 = v ∧ r.2.1 = w) := by
  by_cases l : r.2.1 = v
  · by_cases h : r.2.2 = v
    · simp [tailOf,l,h]
    · simp [tailOf,l,h]
  · by_cases h : r.2.2 = v <;> simp [tailOf,l,h]

theorem tailOf_absent (r : Triple) (v : Nat) :
    tailOf r v = none ↔ v ∉ ends r := by
  by_cases l : r.2.1 = v <;> by_cases h : r.2.2 = v <;>
    simp [tailOf,ends,l,h,eq_comm (a := v)]

def wire (r s : Triple) : Bool :=
  r.1 != s.1 && (tailOf r s.1).isSome && (tailOf r s.1 == tailOf s r.1)

theorem wire_exact (r s : Triple) : wire r s = true ↔
    r.1 ≠ s.1 ∧ ∃ w,tailOf r s.1 = some w ∧ tailOf s r.1 = some w := by
  cases h : tailOf r s.1 <;> simp [wire,h,eq_comm (a := tailOf s r.1)]

theorem wire_sound {r s : Triple} {b : Nat → Bool} (hit : wire r s = true)
    (left : rowHolds r b) (right : rowHolds s b) : b r.1 = b s.1 := by
  obtain ⟨_,w,l,h⟩ := (wire_exact ..).mp hit
  have enters (r : Triple) (v w : Nat) (held : rowHolds r b) (found : tailOf r v = some w) :
      b r.1 = b v ∨ b r.1 = b w := by
    rcases (tailOf_exact ..).mp found with ⟨same₁,same₂⟩ | ⟨same₁,same₂⟩
    · simpa [rowHolds,same₁,same₂] using held
    · have h : b r.1 = b w ∨ b r.1 = b v := by simpa [rowHolds,same₁,same₂] using held
      exact h.elim Or.inr Or.inl
  exact Ports.wire_eq (enters r s.1 w left l) (enters s r.1 w right h)

theorem two_rows_exact (r s : Triple) : Pinned ([r,s],r.1,s.1) ↔
    r.1 ≠ s.1 ∧ ∃ x ∈ ends r,∃ y ∈ ends s,x ≠ s.1 ∧ y ≠ r.1 ∧ x ≠ y := by
  constructor
  · rintro ⟨b,valid,l,h⟩
    have first : ∃ x ∈ ends r,b x = true := by
      rcases valid r (by simp) with matchLeft | matchRight
      · exact ⟨r.2.1,by simp [ends],matchLeft.symm.trans l⟩
      · exact ⟨r.2.2,by simp [ends],matchRight.symm.trans l⟩
    have second : ∃ y ∈ ends s,b y = false := by
      rcases valid s (by simp) with matchLeft | matchRight
      · exact ⟨s.2.1,by simp [ends],matchLeft.symm.trans h⟩
      · exact ⟨s.2.2,by simp [ends],matchRight.symm.trans h⟩
    obtain ⟨x,loc,one⟩ := first
    obtain ⟨y,loc',zero⟩ := second
    have incompatible (u v : Nat) (uYes : b u = true) (vNo : b v = false) : u ≠ v :=
      fun eq => Bool.noConfusion (uYes.symm.trans ((congrArg b eq).trans vNo))
    exact ⟨incompatible _ _ l h,x,loc,y,loc',incompatible _ _ one h,
      (incompatible _ _ l zero).symm,incompatible _ _ one zero⟩
  · rintro ⟨apart,x,xin,y,yin,noX,noY,xy⟩
    let b (v : Nat) := v == r.1 || v == x
    have left : b r.1 = true := by simp [b]
    have right : b s.1 = false := by simp [b,Ne.symm apart,Ne.symm noX]
    have xtrue : b x = true := by simp [b]
    have yfalse : b y = false := by simp [b,noY,Ne.symm xy]
    refine ⟨b,?_,left,right⟩
    intro t present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl
    · simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at xin
      rcases xin with same | same
      · exact .inl (left.trans (same ▸ xtrue).symm)
      · exact .inr (left.trans (same ▸ xtrue).symm)
    · simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at yin
      rcases yin with same | same
      · exact .inl (right.trans (same ▸ yfalse).symm)
      · exact .inr (right.trans (same ▸ yfalse).symm)

private theorem choose_avoiding {r : Triple} (sep : r.2.1 ≠ r.2.2) (v : Nat) :
    ∃ x ∈ ends r,x ≠ v := by
  by_cases h : r.2.1 = v
  · exact ⟨r.2.2,by simp [ends],fun eq => sep (h.trans eq.symm)⟩
  · exact ⟨r.2.1,by simp [ends],h⟩

theorem wire_iff_pair_unsat {r s : Triple} (different : r.1 ≠ s.1)
    (dr : r.2.1 ≠ r.2.2) (ds : s.2.1 ≠ s.2.2) : wire r s = true ↔ ¬ Pinned ([r,s],r.1,s.1) := by
  constructor
  · intro hit
    rintro ⟨b,works,lo,hi⟩
    have eq := wire_sound hit (works r (by simp)) (works s (by simp))
    exact Bool.noConfusion (lo.symm.trans (eq.trans hi))
  · intro no
    have rtail : ∃ z,tailOf r s.1 = some z := by
      cases here : tailOf r s.1 with
      | some z => exact ⟨z,rfl⟩
      | none =>
        have off := (tailOf_absent ..).mp here
        obtain ⟨y,yin,ya⟩ := choose_avoiding ds r.1
        obtain ⟨x,xin,xy⟩ := choose_avoiding dr y
        exact (no ((two_rows_exact ..).mpr ⟨different,x,xin,y,yin,fun h => off (h ▸ xin),ya,xy⟩)).elim
    have stail : ∃ z,tailOf s r.1 = some z := by
      cases here : tailOf s r.1 with
      | some z => exact ⟨z,rfl⟩
      | none =>
        have off := (tailOf_absent ..).mp here
        obtain ⟨x,xin,xb⟩ := choose_avoiding dr s.1
        obtain ⟨y,yin,yx⟩ := choose_avoiding ds x
        exact (no ((two_rows_exact ..).mpr ⟨different,x,xin,y,yin,xb,fun h => off (h ▸ yin),yx.symm⟩)).elim
    obtain ⟨x,xt⟩ := rtail
    obtain ⟨y,yt⟩ := stail
    have member {r : Triple} {v w : Nat} (h : tailOf r v = some w) (distinct : r.2.1 ≠ r.2.2) :
        w ∈ ends r ∧ w ≠ v := by
      rcases (tailOf_exact ..).mp h with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨by simp [ends,b],fun same => distinct (a.trans (same.symm.trans b.symm))⟩
      · exact ⟨by simp [ends,b],fun same => distinct (b.trans (same.trans a.symm))⟩
    have eq : x = y := by
      by_contra h
      obtain ⟨xin,nx⟩ := member xt dr
      obtain ⟨yin,ny⟩ := member yt ds
      exact no ((two_rows_exact ..).mpr ⟨different,x,xin,y,yin,nx,ny,h⟩)
    exact (wire_exact ..).mpr ⟨different,x,xt,by simpa only [eq] using yt⟩

private theorem isolated_row (r : Triple) (p : Nat) (c : Bool) (off : p ≠ r.1)
    (distinct : r.2.1 ≠ r.2.2) : rowHolds r (fun v => if v = p then c else !c) := by
  by_cases first : r.2.1 = p
  · have second : r.2.2 ≠ p := fun h => distinct (first.trans h.symm)
    exact .inr (by simp [off.symm,second])
  · exact .inl (by simp [off.symm,first])

/-- With distinct endpoints, separating any other pair than the centers has a model. -/
theorem two_rows_other_pins (r s : Triple) (a b : Nat) (apart : a ≠ b)
    (dr : r.2.1 ≠ r.2.2) (ds : s.2.1 ≠ s.2.2)
    (one : (a ≠ r.1 ∧ a ≠ s.1) ∨ (b ≠ r.1 ∧ b ≠ s.1)) : Pinned ([r,s],a,b) := by
  have separated (p : Nat) (c : Bool) (offR : p ≠ r.1) (offS : p ≠ s.1) :
      Source [r,s] (fun v => if v = p then c else !c) := by
    intro t present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with h | h
    · subst t
      exact isolated_row r p c offR dr
    · subst t
      exact isolated_row s p c offS ds
  rcases one with ⟨l,h⟩ | ⟨l,h⟩
  · exact ⟨_,separated a true l h,by simp,by simp [apart.symm]⟩
  · exact ⟨_,separated b false l h,by simp [apart],by simp⟩

def wires (f : Form) : Edges :=
  (f.flatMap fun r => ((f.filter (wire r)).map fun s => edge r.1 s.1)).dedup

theorem wire_member {f : Form} {r s : Triple} (l : r ∈ f) (h : s ∈ f) (good : wire r s = true) :
    edge r.1 s.1 ∈ wires f :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,l,List.mem_map_of_mem (List.mem_filter.mpr ⟨h,good⟩)⟩)

theorem wires_exact {f : Form} {e : Nat × Nat} :
    e ∈ wires f ↔ ∃ r ∈ f,∃ s ∈ f,wire r s = true ∧ e = edge r.1 s.1 := by
  constructor
  · intro he
    obtain ⟨r,hr,x⟩ := List.mem_flatMap.mp (List.mem_dedup.mp he)
    obtain ⟨s,chosen,eq⟩ := List.mem_map.mp x
    obtain ⟨hs,hit⟩ := List.mem_filter.mp chosen
    exact ⟨r,hr,s,hs,hit,eq.symm⟩
  · rintro ⟨r,hr,s,hs,hit,rfl⟩
    exact wire_member hr hs hit

theorem wires_respected {f : Form} {b : Nat → Bool} (model : Source f b) :
    Anchors.Respect (wires f) b := by
  intro e eh
  obtain ⟨r,l,s,h,good,rfl⟩ := wires_exact.mp eh
  have same := wire_sound good (model r l) (model s h)
  rcases Nat.le_total r.1 s.1 with order | order
  · simpa [edge,min_eq_left order,max_eq_right order] using same
  · simpa [edge,min_eq_right order,max_eq_left order] using same.symm

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires
