import ResidualChoiceBundleAnchorCapacityNative
import ResidualChoiceBundleAnchorInvariant
import ResidualChoiceBundleOrdinalCapacityExamples

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor

open ConflictTransversal.ClassRelaxation Cslib.Logic.PL
open Interface (Cell)

private def focus : Family := Ordinal.widthCells CompiledPigeon.main 3

private def anchor : Cell := CompiledPigeon.main.getD 31 ((0,none),[])

private def retained : List Nat := [62,63,64,69,70,71,112,113,114,155,156,157]

private def records : List Certificate.Entry :=
  retained.map (fun i => (Certificate.catalog CompiledPigeon.main).getD i (((0,none),[]),0))

private def thin : Links :=
  (Ordinal.numbered focus).flatMap (fun a => (((Ordinal.numbered focus).filter
    (fun b => (a.1.1 != b.1.1) && (a.2 != b.2))).map (fun b => (a.1,b.1))))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem exact_records : catalog focus = records.map Prod.fst := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem record_bounds : retained.all (fun i =>
    decide (i < (Certificate.catalog CompiledPigeon.main).length)) = true := by decide +kernel

private theorem record_present {a : Certificate.Entry} (seen : a ∈ records) :
    a ∈ Certificate.catalog CompiledPigeon.main := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp seen
  have bound := of_decide_eq_true (List.all_eq_true.mp record_bounds i hi)
  rw [List.getD_eq_getElem _ _ bound]
  exact List.getElem_mem bound

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 29000 in
private theorem lower :
    records.all (fun a => records.all (fun b =>
      !(thin.contains (a.1,b.1)) || (Certificate.marked CompiledPigeon.witness a).testBit b.2)) = true := by
  decide +kernel

set_option maxHeartbeats 21000000 in
set_option maxRecDepth 26500 in
private theorem upper :
    records.all (fun a => records.all (fun b =>
      thin.contains (a.1,b.1) || (a.1.1 == b.1.1) || (Ordinal.trace.map Prod.fst).contains (a.1,b.1))) = true := by
  decide +kernel

private theorem agrees (a : Offer) (ha : a ∈ catalog focus) (b : Offer)
    (hb : b ∈ catalog focus) : thin.contains (a,b) = (close CompiledPigeon.main).2.contains (a,b) := by
  rw [exact_records] at ha hb
  obtain ⟨left,hl,rfl⟩ := List.mem_map.mp ha
  obtain ⟨right,hr,rfl⟩ := List.mem_map.mp hb
  by_cases included : thin.contains (left.1,right.1) = true
  · have check := List.all_eq_true.mp (List.all_eq_true.mp lower left hl) right hr
    have bit : (Certificate.marked CompiledPigeon.witness left).testBit right.2 = true := by
      simpa only [included,Bool.not_true,Bool.false_or] using check
    have live := CompiledPigeon.main_pairs_survive (Certificate.member_decode left right
      (record_present hl) (record_present hr) bit)
    rw [included,List.contains_iff_mem.mpr live]
  · have notIncluded := Bool.eq_false_iff.mpr included
    rw [notIncluded]
    symm
    apply Bool.eq_false_iff.mpr
    intro yes
    have live := List.contains_iff_mem.mp yes
    have cert := List.all_eq_true.mp (List.all_eq_true.mp upper left hl) right hr
    have blocked : left.1.1 = right.1.1 ∨ (left.1,right.1) ∈ Ordinal.trace.map Prod.fst := by
      simpa only [notIncluded,Bool.false_or,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] using cert
    rcases blocked with same | removed
    · have initially : (left.1,right.1) ∈ initial CompiledPigeon.main :=
        (iterate_sublist (CompiledPigeon.main,initial CompiledPigeon.main) _).subset live
      exact ((initial_exact _ _ _).mp initially).2.2.1 same
    · exact Ordinal.trace_sound Ordinal.trace_verified _ removed live

set_option maxHeartbeats 27000000 in
set_option maxRecDepth 27000 in
theorem compiled_main_rejected : reject (close CompiledPigeon.main) = true := by
  have inScope : anchor ∈ focus := by decide +kernel
  have anchorWidth : anchor.2.length = 3 := by decide +kernel
  have half : attempt thin anchor focus = true := by decide +kernel
  have verified : attempt (close CompiledPigeon.main).2 anchor focus = true := by
    rw [← attempt_depends_on_scope inScope agrees]
    exact half
  have same : (close CompiledPigeon.main).1 = CompiledPigeon.main :=
    iterate_fst (CompiledPigeon.main,initial CompiledPigeon.main) _
  have seen : anchor ∈ (close CompiledPigeon.main).1 := by
    rw [same]
    exact (List.mem_filter.mp inScope).1
  apply List.any_eq_true.mpr
  refine ⟨anchor,seen,?_⟩
  unfold probe
  rw [same,anchorWidth]
  exact (Bool.or_eq_true _ _).mpr (Or.inl verified)

theorem compiled_pigeon_rejected : rejectThreeSAT CompiledPigeon.source = true := by
  unfold rejectThreeSAT
  rw [CompiledPigeon.prepared_eq]
  have seen : CompiledPigeon.main ∈ CompiledPigeon.partition := by simp [CompiledPigeon.partition]
  exact List.any_eq_true.mpr ⟨close CompiledPigeon.main,List.mem_map_of_mem seen,compiled_main_rejected⟩

def reversedMenus (cells : Family) : Family := cells.map (fun a => (a.1,a.2.reverse))

private theorem reverse_perm (cells : Family) : List.Forall₂ MenuPerm cells (reversedMenus cells) := by
  induction cells with
  | nil => exact List.Forall₂.nil
  | cons a rest ih =>
    exact List.Forall₂.cons ⟨rfl,(List.reverse_perm a.2).symm⟩ ih

theorem reject_reversedMenus (board : Board) : reject (reversedMenus board.1,board.2) = reject board := by
  rcases board with ⟨cells,ls⟩
  exact (reject_menu_perm ls (reverse_perm cells)).symm

theorem compiled_main_rejected_after_menu_reversal :
    let board := close CompiledPigeon.main
    reject (reversedMenus board.1,board.2) = true :=
  (reject_reversedMenus (close CompiledPigeon.main)).trans compiled_main_rejected

theorem previous_order_counterexample_rejected :
    let board : Board := (Ordinal.demo Ordinal.reversedFirstPair,initial (Ordinal.demo Ordinal.demoPalette))
    Ordinal.rejectAny board = false ∧ reject board = true := by
  exact ⟨Ordinal.ordinal_test_is_order_sensitive.2.1,by decide +kernel⟩

private def coins (n : Nat) : List Bundle :=
  (List.range n).map (fun i => [Sum.inl i])

private def uneven : Family :=
  [((0,none),coins 3),((1,none),coins 3),((2,none),coins 3),
    ((3,none),coins 4),((4,none),coins 4),((5,none),coins 6)]

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 21000 in
theorem matching_detects_proper_subset_overload :
    let board : Board := (uneven,initial uneven)
    board.1.length = 6 ∧ (coins 6).length = 6 ∧
      Ordinal.rejectAny board = false ∧ reject board = true := by
  decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor
