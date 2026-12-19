import ResidualPhaseProductZoneDecision
import ResidualPhaseSharedProductExamples

namespace CanonicalResidual.ProjectionWidth.ProductZone

open Cslib.Logic.PL
open Unate (Phases)
open SharedProduct (Prepared short)

set_option maxHeartbeats 450000
set_option maxRecDepth 4096

private theorem no_affected {d : Prepared} {r : Clause Nat}
    (outside : ∀ l ∈ r, l.1 ∉ (short d).distinctVars) : affected (board d) r = [] := by
  cases found : affected (board d) r with
  | nil => rfl
  | cons e tail =>
    have hit : e ∈ affected (board d) r := found.symm ▸ List.mem_cons_self
    obtain ⟨used,l,hl,inside⟩ := affected_spec.mp hit
    exact (outside l hl (entry_scope used inside)).elim

private def wide : Clause Nat := [(0,true),(1,true),(2,true),(3,true)]
private def remote : Clause Nat := [(5,true),(4,true),(6,true)]
private def splitFixture : Phases :=
  ([[(0,true),(1,true)],[(4,true),(5,true)]],[[(2,true),(3,true)],[(4,true),(6,true)]])

theorem independent_ternary_needs_no_local_check :
    let d := SharedProduct.prepare splitFixture
    wide ∈ d.2.2 ∧ SharedProduct.probe ((d.1,d.2.1),wide) = none ∧
      affected (board d) wide = [] ∧ probeBoard (board d) wide = some false ∧ Counter (short d) wide := by
  let d := SharedProduct.prepare splitFixture
  have old : wide ∈ d.2.2 ∧ SharedProduct.probe ((d.1,d.2.1),wide) = none :=
    SharedProduct.independent_ternary_can_leave_a_probe_unknown
  have free : wide.all (fun l => !(short d).distinctVars.contains l.1) = true := by decide +kernel
  have empty : affected (board d) wide = [] := no_affected (fun l hl h => by
    have test := List.all_eq_true.mp free l hl
    simp [h] at test)
  have consistent : Unate.consistent wide = true := by decide +kernel
  have answer : probeBoard (board d) wide = some false := by
    rw [probeBoard,ite_eq_left consistent,localAnswers,empty]
    rfl
  exact ⟨old.1,old.2,empty,answer,⟨(· == 4),by decide +kernel,by decide +kernel⟩⟩

private def binaryRow : Clause Nat := [(0,true),(1,true)]
private def localWide : Clause Nat := [(0,true),(2,true),(3,true),(10,true)]
private def withLocal : Prepared := ([binaryRow],[remote],[localWide])
private def separator (v : Nat) : Bool := v < 4

private theorem local_name {e : Entry} (he : e ∈ affected (board withLocal) localWide) :
    0 ∈ e.1 := by
  obtain ⟨used,l,hl,inside⟩ := affected_spec.mp he
  have names := entry_scope used inside
  have test : localWide.all (fun l =>
    !(short withLocal).distinctVars.contains l.1 || l.1 == 0) = true := by decide +kernel
  have eq := List.all_eq_true.mp test l hl
  have here : l.1 = 0 := by simpa [names] using eq
  exact here ▸ inside

private theorem local_only_binary {e : Entry} (he : e ∈ affected (board withLocal) localWide) :
    e.2.2 = [] := by
  have used : e ∈ (Component.zones (short withLocal)).map (slice withLocal) := (affected_spec.mp he).1
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp used
  have here : 0 ∈ s := by
    rw [show s = e.1 from congrArg Prod.fst eq]
    exact local_name he
  have no : ¬ TwoTerminal.touches s remote = true := by
    intro touched
    obtain ⟨l,hl,inside⟩ := (TwoTerminal.touches_iff s remote).mp touched
    unfold Component.zones at hs
    obtain ⟨root,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
    have ok : (Component.links (short withLocal)).eval separator = true := by decide +kernel
    have same := ((Component.zone_mem.mp here).2 separator ok).symm.trans
      ((Component.zone_mem.mp inside).2 separator ok)
    have all : remote.all (fun l => !separator l.1) = true := by decide +kernel
    have falseh : separator l.1 = false := by
      have test := List.all_eq_true.mp all l hl
      cases marked : separator l.1 <;> simp_all
    rw [falseh] at same
    exact Bool.false_ne_true same.symm
  rw [← eq]
  simp [slice,withLocal,TwoTerminal.localRows,no]

theorem one_touched_component_is_checked :
    (affected (board withLocal) localWide).length = 1 ∧
      probeBoard (board withLocal) localWide = some false := by
  have hit : ∃ e ∈ affected (board withLocal) localWide, 0 ∈ e.1 := by
    obtain ⟨s,hs,hz⟩ := zone_member (f := short withLocal) (r := binaryRow) (l := (0,true))
      (by decide +kernel) (by decide +kernel)
    exact ⟨slice withLocal s,affected_spec.mpr ⟨List.mem_map_of_mem hs,(0,true),by decide +kernel,hz⟩,hz⟩
  obtain ⟨e,he,inside⟩ := hit
  have single : (affected (board withLocal) localWide).length = 1 := by
    have disjoint : (affected (board withLocal) localWide).Nodup := List.nodup_dedup _
    have sub : affected (board withLocal) localWide ⊆ [e] := fun t ht =>
      List.mem_singleton.mpr (entries_same (affected_spec.mp ht).1 (affected_spec.mp he).1 (local_name ht) inside)
    have upper := disjoint.length_le_of_subset sub
    have lower := List.length_pos_of_mem he
    simp at upper
    omega
  have shape : ∀ r ∈ withLocal.1, r.length ≤ 2 := by
    intro s hs
    cases List.mem_singleton.mp hs
    decide +kernel
  have known := probeBoard_total (es := board withLocal) (r := localWide) (fun _ t ht => by
    have localShape := local_binary shape (affected_spec.mp ht).1
    apply SharedProduct.probe_total
    right
    apply (SharedProduct.binary_spec _).mpr
    change ∀ s ∈ SharedProduct.pinned (t.2,localTarget t localWide) ++
      SharedProduct.refineRows (SharedProduct.pinned (t.2,localTarget t localWide)) t.2.2, s.length ≤ 2
    simpa only [local_only_binary ht,SharedProduct.refineRows,List.flatMap_nil,List.append_nil] using
      SharedProduct.pinned_binary (q := (t.2,localTarget t localWide)) localShape)
  obtain ⟨b,result⟩ := Option.isSome_iff_exists.mp known
  let a (v : Nat) := v == 1 || v == 4
  have good : (short withLocal).eval a = true := by decide +kernel
  have bad : localWide.eval a = false := by decide +kernel
  have claim := probeBoard_exact ⟨a,good⟩ shape result
  have no : b = false := Bool.eq_false_iff.mpr (fun yes => claim.mp yes ⟨a,good,bad⟩)
  exact ⟨single,no ▸ result⟩

private def impossibleRows : CNF Nat := [[(4,true)],[(4,false)]]
private def impossible : Prepared := (impossibleRows,[],[wide])

theorem unaffected_component_needs_a_model :
    probeBoard (board impossible) wide = some false ∧ ¬ Counter (short impossible) wide ∧
      summarize (impossibleRows,impossibleRows) = some [[]] := by
  have check : wide.all (fun l => !(short impossible).distinctVars.contains l.1) = true := by decide +kernel
  have empty := no_affected (d := impossible) (r := wide) (fun l hl h => by
    have test := List.all_eq_true.mp check l hl
    simp [h] at test)
  have consistent : Unate.consistent wide = true := by decide +kernel
  have noModel (a : Nat → Bool) : impossibleRows.eval a ≠ true := by
    cases h : a 4 <;> simp [impossibleRows,CNF.eval_cons,Clause.eval_cons,Literal.eval,h]
  refine ⟨?_,fun ⟨a,good,_⟩ => noModel a good,?_⟩
  · rw [probeBoard,ite_eq_left consistent,localAnswers,empty]
    rfl
  · have small : Mixed.binary (impossibleRows,impossibleRows) = true := by decide +kernel
    have unsat : ¬ solvable (impossibleRows,impossibleRows) = true := by
      intro claimed
      obtain ⟨a,h | h⟩ := (solvable_exact ((Mixed.binary_spec _).mp small)).mp claimed
      · exact noModel a h
      · exact noModel a h
    rw [summarize,ite_eq_left small,ite_eq_right unsat]

end CanonicalResidual.ProjectionWidth.ProductZone

#print axioms CanonicalResidual.ProjectionWidth.ProductZone.independent_ternary_needs_no_local_check
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.one_touched_component_is_checked
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.unaffected_component_needs_a_model
