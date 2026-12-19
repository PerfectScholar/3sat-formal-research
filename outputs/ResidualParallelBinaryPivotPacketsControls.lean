import ResidualParallelBinaryPivotPackets

namespace CanonicalResidual.PinSummary.ExteriorScope.ParallelBinaryPivotPackets.Controls

open Cslib.Logic.PL
open PhaseJoin Cofactor
open GuardComponents (Block accepts)
open PrivatePivotBinaryInterface (raw blocks)
open BinaryComponentInterface (inside majority binary_cnf_majority)
open BinaryPivotClosurePackets (collect collect_width collect_sound)
open AffineConditionedPackets (Source)
open BinaryExactClosurePackets (entails entails_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundary_exact)

set_option maxHeartbeats 350000
set_option maxRecDepth 24000
attribute [local irreducible] RelativeBinaryClosurePackets.close BinaryPivotClosurePackets.attempt

def spokes (v : Nat) : CNF Nat :=
  [[(0,true),(1,true),(v,true)],[(0,true),(1,false),(v,false)]]

def link (u v : Nat) : Clause Nat := [(2,true),(u,true),(v,true)]
def guard : Clause Nat := [(2,true)]
def guarded (s : Bool) : Clause Nat := guard ++ [(10,s)]

def packet : CNF Nat := spokes 10 ++ spokes 11 ++ spokes 12 ++ spokes 13 ++
  [link 10 11,link 10 12,link 10 13,link 11 12,link 11 13,link 12 13,guarded false,guarded true]

def cut := BinaryComponentInterface.highNames packet 8
def block : Block := (blocks (packet,cut)).headD []
def source : Source := (AffineCoordinatePackets.board (raw block),raw block)

theorem selected_ports : cut = [0,1,2] := by decide +kernel
theorem one_raw_block : blocks (packet,cut) = [block] := by decide +kernel

private theorem source_member (r : Clause Nat) : r ∈ source.2 ↔ r ∈ packet := by
  have forward : source.2.all packet.contains = true := by decide +kernel
  have backward : packet.all source.2.contains = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward r h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp backward r h)⟩

private theorem guard_mem (b : Bool) : guarded b ∈ source.2 :=
  (source_member _).mpr (by cases b <;> simp [packet])

theorem guard_learned : guard ∈ collect (raw block) := by
  change guard ∈ RelativeBinaryClosurePackets.close source
  have pool := RelativeBinaryClosurePackets.pool_of_source_subclause (guard_mem false)
    (by decide : guard.length ≤ 2) (List.subset_append_left guard [(10,false)])
  exact RelativeBinaryClosurePackets.close_adds pool (List.mem_append_left _ (guard_mem false))
    (List.mem_append_left _ (guard_mem true))
    (RelativeBinaryClosurePackets.eliminate_guard source.1 guard 10)

theorem summary_forces_guard (a : Assignment) (on : (summary block).eval a = true) :
    guard.eval a = true := by
  obtain ⟨w,model,agree⟩ := (boundary_exact (collect_width (raw block)) (inside block) a).mp on
  have atPort : 2 ∈ inside block := by decide +kernel
  have yes := (CNF.eval_eq_true_iff ..).mp model guard guard_learned
  simpa only [guard,Clause.eval_cons,Clause.eval_nil,Literal.eval,agree _ atPort] using yes

theorem live_singletons : unitOnly (live (summary block) block) = true := by
  have layout : block.all (fun r => (r.2.length == 1) || (r.1 == guard)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨used,live_⟩ := List.mem_filter.mp hr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp layout r used) with width | guardedRow
  · exact width
  · have same := beq_iff_eq.mp guardedRow
    have removed : entails (summary block) r.1 = true := by
      rw [same]
      exact (entails_exact (summary_width _) _).mpr summary_forces_guard
    simp [removed] at live_

private theorem block_used : block ∈ blocks (packet,cut) := by simp [one_raw_block]

theorem extend_all (x : Assignment) (on : guard.eval x = true) :
    accepts block x (fun _ => !(x 1)) := by
  apply (PrivatePivotBinaryInterface.raw_eval block_used x _).mp
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have row := (source_member r).mp used
  let a := blend cut x (fun _ => !(x 1))
  have atX : a 0 = x 0 := by simp [a,blend,selected_ports]
  have atT : a 1 = x 1 := by simp [a,blend,selected_ports]
  have atQ : a 2 = true := by simpa [a,blend,selected_ports,guard,Clause.eval_cons,Literal.eval] using on
  have h10 : a 10 = !(x 1) := by simp [a,blend,selected_ports]
  have h11 : a 11 = !(x 1) := by simp [a,blend,selected_ports]
  have h12 : a 12 = !(x 1) := by simp [a,blend,selected_ports]
  have h13 : a 13 = !(x 1) := by simp [a,blend,selected_ports]
  change r.eval a = true
  simp only [packet,spokes,link,guarded,guard,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at row
  rcases row with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases h : x 1 <;> simp [Clause.eval_cons,Literal.eval,atX,atT,atQ,h10,h11,h12,h13,h]

theorem joint_compiler_accepts : (certify block).isSome = true :=
  certify_of_lift live_singletons (fun x on => ⟨_,extend_all x (summary_forces_guard x on)⟩)

def first : Assignment := fun v => v == 0 || v == 2
def second : Assignment := fun v => v == 2 || decide (10 ≤ v)
def third : Assignment := fun v => v == 1 || v == 2

theorem single_pivot_declines {v : Nat}
    (used : v ∈ BinaryPivotClosurePackets.privateNames (raw block) (inside block)) :
    BinaryPivotClosurePackets.attempt (raw block,v) (collect (raw block)) = none := by
  cases h : BinaryPivotClosurePackets.attempt (raw block,v) (collect (raw block)) with
  | none => rfl
  | some g =>
    have exact_ := BinaryPivotClosurePackets.attempt_exact (p := (raw block,v))
      (g := collect (raw block)) (collect_width _) (fun _ => collect_sound) h
    have lifts (a : Assignment) (good : (raw block).eval a = true) : g.eval a = true :=
      (exact_ a).mpr ⟨a v,by simpa only [Function.update_eq_self] using good⟩
    have a := lifts first (by decide +kernel)
    have b := lifts second (by decide +kernel)
    have c := lifts third (by decide +kernel)
    let m := majority first second third
    have mm : g.eval m = true :=
      binary_cnf_majority (BinaryPivotClosurePackets.attempt_width h) a b c
    obtain ⟨bit,good⟩ := (exact_ m).mp mm
    have name0 : 0 ∈ inside block := by decide +kernel
    have name1 : 1 ∈ inside block := by decide +kernel
    have apart0 : 0 ≠ v := fun eq => BinaryPivotClosurePackets.private_off used (eq ▸ name0)
    have apart1 : 1 ≠ v := fun eq => BinaryPivotClosurePackets.private_off used (eq ▸ name1)
    have m0 : m 0 = false := by decide +kernel
    have m1 : m 1 = false := by decide +kernel
    have m10 : m 10 = false := by decide +kernel
    have m11 : m 11 = false := by decide +kernel
    have denied (w : Nat) (still : w ≠ v) (off : m w = false)
        (seen : [(0,true),(1,true),(w,true)] ∈ packet) : False := by
      have row := (CNF.eval_eq_true_iff ..).mp good _ ((source_member _).mpr seen)
      simp [Clause.eval_cons,Literal.eval,Function.update_of_ne,apart0,apart1,still,m0,m1,off] at row
    exact False.elim (if eq : (10 : Nat) = v then denied 11 (by omega) m11 (by decide +kernel)
      else denied 10 eq m10 (by decide +kernel))

theorem all_single_pivots_decline :
    BinaryPivotClosurePackets.eliminate (raw block) (inside block) = none := by
  exact List.findSome?_eq_none_iff.mpr (fun _ used => single_pivot_declines used)

theorem packet_decides : solveWith 0 packet = some true := by
  obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp joint_compiler_accepts
  have prepared : prepare (packet,cut) = some ([],g.dedup) := by
    simp [prepare,one_raw_block,report,hit,AffinePairPackets.merge]
  have finish := AffinePairPackets.finish_small_presentation (prepare_exact prepared).1
    (H := []) (by simp) (fun _ => Iff.rfl)
  have complete : (decideCut (packet,cut)).isSome = true := by
    simpa [decideCut,prepared] using finish
  obtain ⟨ans,result⟩ := Option.isSome_iff_exists.mp complete
  have used : cut ∈ CoveredPairClosure.candidates packet := by decide +kernel
  cases h : locate packet with
  | none =>
    have missing : decideCut (packet,cut) = none := (List.findSome?_eq_none_iff.mp h) cut used
    exact (Option.some_ne_none ans (result.symm.trans missing)).elim
  | some b =>
    have found : solveWith 0 packet = some b := by simp [solveWith,h]
    have sat : packet.Satisfiable := ⟨first,by decide +kernel⟩
    exact found.trans (congrArg some ((solve_with_exact found).mpr sat))

end CanonicalResidual.PinSummary.ExteriorScope.ParallelBinaryPivotPackets.Controls
