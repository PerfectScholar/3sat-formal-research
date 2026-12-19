import ResidualBinaryPivotClosurePackets
import ResidualContextualBinaryPivot

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryPivotClosurePackets.Controls

open Cslib.Logic.PL
open PhaseJoin Cofactor
open GuardComponents (Block)
open PrivatePivotBinaryInterface (raw blocks)
open BinaryComponentInterface (inside majority binary_cnf_majority)
open AffineConditionedPackets (Source)

set_option maxHeartbeats 230000
set_option maxRecDepth 26000
attribute [local irreducible] RelativeBinaryClosurePackets.close BinaryExactClosurePackets.certify
  ContextualBinaryPivot.summary

def gate : Clause Nat := [(0,true),(1,true)]
def guarded (sign : Bool) : Clause Nat := gate ++ [(5,sign)]

def packet : CNF Nat :=
  [[(0,true),(2,true),(4,true)],[(0,true),(3,false),(4,true)],
   [(1,true),(3,true),(4,false)],[(1,true),(2,false),(4,false)],
   guarded false,guarded true,[(5,false),(5,true),(4,true)]]

def cut := CoveredPairClosure.pinnedExcept packet (4,5)
def block : Block := (blocks (packet,cut)).headD []
def source : Source := (AffineCoordinatePackets.board (raw block),raw block)
def pivot : BoundedPivot.Input := (raw block,4)

private theorem source_member (r : Clause Nat) : r ∈ source.2 ↔ r ∈ packet := by
  have forward : source.2.all packet.contains = true := by decide +kernel
  have backward : packet.all source.2.contains = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward r h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp backward r h)⟩

private theorem guard_mem (b : Bool) : guarded b ∈ source.2 :=
  (source_member _).mpr (by cases b <;> simp [packet])

theorem gate_learned : gate ∈ collect (raw block) := by
  change gate ∈ RelativeBinaryClosurePackets.close source
  have ready := RelativeBinaryClosurePackets.pool_of_source_subclause (guard_mem false)
    (by decide : gate.length ≤ 2) (List.subset_append_left gate [(5,false)])
  exact RelativeBinaryClosurePackets.close_adds ready (List.mem_append_left _ (guard_mem false))
    (List.mem_append_left _ (guard_mem true))
    (RelativeBinaryClosurePackets.eliminate_guard source.1 gate 5)

theorem gate_lifts (a : Assignment) (on : gate.eval a = true) :
    (raw block).eval (Function.update a 4 (!(a 0))) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have seen := (source_member r).mp used
  simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h5 : a 5 <;>
    simp [guarded,gate,Clause.eval_cons,Literal.eval,Function.update,h0,h1,h5] at on ⊢

theorem projected_compiles : (binary block).isSome = true := by
  have eligible : 4 ∈ privateNames (raw block) (inside block) := by decide +kernel
  have tested : (attempt pivot (collect (raw block))).isSome = true := by
    apply candidate_of_presentation (h := [gate]) (collect_width _)
    · intro r used
      have eq : r = gate := by simpa using used
      subst r
      exact gate_learned
    · have checked : (CNF.vars ([gate] : CNF Nat)).all (survivors pivot).contains = true := by decide +kernel
      exact fun v used => List.contains_iff_mem.mp (List.all_eq_true.mp checked v used)
    · intro a on
      exact ⟨!(a 0),gate_lifts a ((CNF.eval_eq_true_iff ..).mp on gate (by simp))⟩
  obtain ⟨h,got⟩ := Option.isSome_iff_exists.mp (eliminate_of_available eligible tested)
  simp [binary,got]

def first : Assignment := fun v => v == 0
def second : Assignment := fun v => v == 1 || v == 4
def third : Assignment := fun v => v == 1 || v == 2

theorem raw_compiler_declines : BinaryExactClosurePackets.certify source = none := by
  cases h : BinaryExactClosurePackets.certify source with
  | none => rfl
  | some g =>
    have exact_ := BinaryExactClosurePackets.certify_exact h
      (fun _ => AffineCoordinatePackets.board_sound (f := raw block))
    have a : source.2.eval first = true := by decide +kernel
    have b : source.2.eval second = true := by decide +kernel
    have c : source.2.eval third = true := by decide +kernel
    have model := binary_cnf_majority (BinaryExactClosurePackets.certify_width h)
      ((exact_ _).mpr a) ((exact_ _).mpr b) ((exact_ _).mpr c)
    have zero : source.2.eval (majority first second third) = false := by decide +kernel
    exact False.elim (Bool.noConfusion (zero.symm.trans ((exact_ _).mp model)))

def sideA : Assignment := first
def sideB : Assignment := fun v => v == 1
def sideC : Assignment := fun v => v == 2

theorem local_context_declines : ContextualBinaryPivot.summary pivot = none := by
  cases h : ContextualBinaryPivot.summary pivot with
  | none => rfl
  | some g =>
    have wide : ∀ r ∈ pivot.1,r.length ≤ 3 := by
      have checked : pivot.1.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
      exact fun r used => of_decide_eq_true (List.all_eq_true.mp checked r used)
    have hit : (ContextualBinaryPivot.summary pivot).isSome = true := by simp [h]
    obtain ⟨q,thin,exact_⟩ := (ContextualBinaryPivot.summary_complete wide).mp hit
    have pass (b : Bool) (a : Assignment)
        (valid : (ContextualBinaryPivot.withFrame pivot b).eval a = true) : q.eval a = true := by
      apply (exact_ a).mpr
      apply (ContextualBinaryPivot.phases_eval pivot a).mp
      exact ⟨_,by cases b <;> simp [ContextualBinaryPivot.phases],valid⟩
    have checkA : q.eval sideA = true := pass false _ (by decide +kernel)
    have checkB : q.eval sideB = true := pass true _ (by decide +kernel)
    have checkC : q.eval sideC = true := pass false _ (by decide +kernel)
    let m := majority sideA sideB sideC
    have mm : q.eval m = true := binary_cnf_majority thin checkA checkB checkC
    obtain ⟨_,bit,good⟩ := (exact_ m).mp mm
    have miss (b : Bool) : (BoundedPivot.phase pivot b).eval m = false := by cases b <;> decide +kernel
    exact False.elim (Bool.noConfusion ((miss bit).symm.trans good))

theorem packet_decides : solveWith 0 packet = some true := by
  obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp projected_compiles
  have split : blocks (packet,cut) = [block] := by decide +kernel
  have prepared : prepare (packet,cut) = some ([],g.dedup) := by
    simp [prepare,split,report,hit,AffinePairPackets.merge]
  have finish := AffinePairPackets.finish_small_presentation (prepare_exact prepared).1
      (H := []) (by simp) (fun _ => Iff.rfl)
  have complete : (decideCut (packet,cut)).isSome = true := by
    simpa [decideCut,prepared] using finish
  obtain ⟨answer,result⟩ := Option.isSome_iff_exists.mp complete
  have used : cut ∈ CoveredPairClosure.candidates packet := by decide +kernel
  cases h : locate packet with
  | none =>
    have missing : decideCut (packet,cut) = none :=
      (List.findSome?_eq_none_iff.mp h) cut used
    exact (Option.some_ne_none answer (result.symm.trans missing)).elim
  | some b =>
    have found : solveWith 0 packet = some b := by simp [solveWith,h]
    have sat : packet.Satisfiable := ⟨first,by decide +kernel⟩
    exact found.trans (congrArg some ((solve_with_exact found).mpr sat))

end CanonicalResidual.PinSummary.ExteriorScope.BinaryPivotClosurePackets.Controls
