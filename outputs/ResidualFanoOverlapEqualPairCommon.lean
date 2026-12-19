import ResidualFanoOverlapEqualPair

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder
open OppositePair (Split splits pairRows)
open Projection (inside)
open LiteralSelector.NAEMotif (nae neg)
open Feedback (Base)

set_option maxHeartbeats 1700000

private theorem covered_name {p : Located} {t : Split} {v : Nat}
    (placed : t ∈ splits p.1) (hit : touches (v,p.2,t) = true) : v ∈ ScopedBinary.scope p := by
  rcases (touches_exact v p.2 t).mp hit with rfl | rfl | rfl
  · exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    simp only [splits,List.mem_cons,List.not_mem_nil,or_false] at placed
    rcases placed with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inside]
  · apply List.mem_cons_of_mem
    simp only [splits,List.mem_cons,List.not_mem_nil,or_false] at placed
    rcases placed with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inside]

theorem preferred_if_shared {q : Selection} {v : Nat} (nonempty : q.2 ≠ [])
    (each : ∀ p ∈ q.2,(choose ((q.1,some v),p)).isSome = true) :
    (preferred q).isSome = true := by
  apply preferred_complete ?_ each
  cases desc : q.2 with
  | nil => exact (nonempty desc).elim
  | cons p tail =>
    have accepted := each p (desc.symm ▸ List.mem_cons_self)
    have present : v ∈ ScopedBinary.scope p := by
      cases chosen : choose ((q.1,some v),p) with
      | none => simp [chosen] at accepted
      | some t =>
        obtain ⟨placed,_,hit⟩ := choose_spec chosen
        exact covered_name (p := p) placed hit
    exact present

theorem pivotNames_bound (ps : List Located) : (pivotNames ps).length ≤ 5 := by
  cases ps with
  | nil => decide
  | cons p ps => exact Nat.le_refl 5

private theorem pair_width {g x : Nat} {r : Clause Nat} (h : r ∈ pairRows (g,x)) : r.length ≤ 2 := by
  simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> exact Nat.le_refl 2

private theorem remainder_rows {g v : Nat} {s : Split} (shares : touches (v,g,s) = true)
    {r : Clause Nat} (h : r ∈ remainder (g,s)) : r.length = 3 ∧ CommonPivot.touches v r = true := by
  simp only [remainder,nae,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases (touches_exact v g s).mp shares with rfl | rfl | rfl <;>
    rcases h with rfl | rfl <;> simp [CommonPivot.touches,neg]

theorem wide_rows_share {q : Base} {v : Nat} (narrow : LocalBinary.Binary q.1)
    (picked : preferred (context q) = some v) :
    ∀ r ∈ compile q, 2 < r.length → r.length = 3 ∧ CommonPivot.touches v r = true := by
  intro r included wide
  change r ∈ frame q ++ fragments (((context q).1,preferred (context q)),q.2) at included
  rcases List.mem_append.mp included with outside | body
  · have small : r.length ≤ 2 := by
      rcases List.mem_append.mp outside with base | ties
      · exact narrow _ base
      · obtain ⟨_,_,row⟩ := List.mem_flatMap.mp ties
        exact tie_width row
    exact (Nat.not_le_of_lt wide small).elim
  · obtain ⟨p,used,h⟩ := List.mem_flatMap.mp body
    change r ∈ fragment (((context q).1,preferred (context q)),p) at h
    rw [picked] at h
    have success := preferred_spec picked p used
    cases chosen : choose (((context q).1,some v),p) with
    | none => simp [chosen] at success
    | some t =>
      have tested := (choose_spec chosen).2.2
      simp only [fragment,chosen,Option.elim_some,factored] at h
      rcases List.mem_append.mp h with binary | ternary
      · exact (Nat.not_le_of_lt wide (pair_width binary)).elim
      · exact remainder_rows tested ternary

private theorem has_wide {q : Base} {v : Nat} (nonempty : q.2 ≠ [])
    (picked : preferred (context q) = some v) : ∃ r ∈ compile q, r.length = 3 := by
  have one : ∃ p, p ∈ q.2 := by
    cases h : q.2 with
    | nil => exact (nonempty h).elim
    | cons p rest => exact ⟨p,List.mem_cons_self⟩
  obtain ⟨p,hp⟩ := one
  have accepted := preferred_spec picked p hp
  cases found : choose (((context q).1,some v),p) with
  | none => simp [found] at accepted
  | some t =>
    let r : Clause Nat := [(p.2,true),(t.2.2.1,true),(t.2.2.2,true)]
    refine ⟨r,?_,rfl⟩
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨p,hp,?_⟩
    change r ∈ fragment (((context q).1,preferred (context q)),p)
    rw [picked]
    simp only [fragment,found,Option.elim_some,factored]
    exact List.mem_append_right _ List.mem_cons_self

theorem tryCommon_defined {f : CNF Nat} {v : Nat}
    (shape : ∀ r ∈ f, 2 < r.length → r.length = 3 ∧ CommonPivot.touches v r = true)
    (wide : ∃ r ∈ f,r.length = 3) : (CommonPivot.tryCommon f).isSome = true := by
  let q := LocalBinary.start f
  have startShape : BatchBinary.shape q = true := by
    apply (BatchBinary.shape_iff _).mpr
    constructor
    · intro r included
      exact of_decide_eq_true (List.mem_filter.mp included).2
    · intro r included
      obtain ⟨used,notBinary⟩ := List.mem_filter.mp included
      have large : 2 < r.length := by simpa [LocalBinary.isBinary,Nat.not_le] using notBinary
      exact (shape r used large).1
  have common' : CommonPivot.common q.2 v = true := by
    apply List.all_eq_true.mpr
    intro r included
    obtain ⟨used,notBinary⟩ := List.mem_filter.mp included
    have large : 2 < r.length := by simpa [LocalBinary.isBinary,Nat.not_le] using notBinary
    exact (shape r used large).2
  obtain ⟨r,hr,three⟩ := wide
  have inTodo : r ∈ q.2 := List.mem_filter.mpr ⟨hr,by simp [LocalBinary.isBinary,three]⟩
  have found : (CommonPivot.find q.2).isSome = true := by
    cases todo : q.2 with
    | nil => exact (List.not_mem_nil (todo ▸ inTodo)).elim
    | cons row rest =>
      rw [todo] at common'
      exact CommonPivot.find_exists common'
  change (CommonPivot.tryPivot q).isSome = true
  unfold CommonPivot.tryPivot
  rw [ite_eq_left startShape]
  cases h : CommonPivot.find q.2 <;> simp [h] at found ⊢

theorem covered_decision {q : Base} {v : Nat} (narrow : LocalBinary.Binary q.1) (nonempty : q.2 ≠ [])
    (picked : preferred (context q) = some v) : (decidePrepared (compile q)).isSome = true := by
  have yes := tryCommon_defined (wide_rows_share narrow picked) (has_wide nonempty picked)
  cases choice : CommonPivot.tryCommon (compile q) <;> simp [choice,decidePrepared] at yes ⊢

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair
