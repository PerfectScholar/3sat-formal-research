import ModThreeMixedDemandSupport
import ReplayExclusiveRows1765

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSupport.Replay

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open ExclusiveChoice (Demands Hits Scope)

set_option maxHeartbeats 9800000
set_option maxRecDepth 36000

private def labels := List.range 3
private def key (g i : Nat) := 3*g+i
private def block (g : Nat) : Scope := labels.map (key g)
def groups : Demands := [block 0,block 1,block 2]

private def noBoth (i j : Nat) : Clause Nat := [(i,false),(j,false)]

private def inside (g : Nat) : CNF Nat :=
  [noBoth (key g 0) (key g 1),noBoth (key g 0) (key g 2),noBoth (key g 1) (key g 2)]

private def frame : CNF Nat := inside 0 ++ inside 1 ++ inside 2

private def across (u v : Nat) (ban : Nat → Nat → Bool) : CNF Nat :=
  labels.flatMap fun i => (labels.filter (ban i)).map fun j => noBoth (key u i) (key v j)

private theorem across_mem {u v i j : Nat} {ban : Nat → Nat → Bool}
    (hi : i ∈ labels) (hj : j ∈ labels) (h : ban i j = true) :
    noBoth (key u i) (key v j) ∈ across u v ban :=
  List.mem_flatMap.mpr ⟨i,hi,List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,h⟩)⟩

-- A's last option has no partner in C. The last option in B
-- can use only that deleted option in A. C's last option also drops.
private def cascade : CNF Nat := frame ++
  across 0 2 (fun i j => (i == 2) || (j == 2)) ++
  across 0 1 (fun i j => (i != 2) && (j == 2))

private def once : Demands := [[0,1],[3,4,5],[6,7]]
private def twice : Demands := [[0,1],[3,4],[6,7]]

theorem cascade_first : step (build cascade) groups = once := by decide +kernel
theorem cascade_second : step (build cascade) once = twice := by decide +kernel
theorem cascade_fixed : step (build cascade) twice = twice := by decide +kernel

theorem cascade_closes : close (build cascade) groups = twice := by
  let next := step (build cascade)
  have two : (next^[2]) groups = twice := by
    rw [Function.iterate_succ_apply',Function.iterate_one]
    change step (build cascade) (step (build cascade) groups) = twice
    rw [cascade_first,cascade_second]
  change (next^[7+2]) groups = twice
  rw [Function.iterate_add_apply,two,Function.iterate_fixed cascade_fixed]

theorem cascade_decided : settle cascade groups = some true := by
  rw [settle,cascade_closes]
  decide +kernel

theorem cascade_previous_unresolved : ExclusiveRows.settle cascade groups = none := by decide +kernel

-- A and B must choose the same option, and so must B and C.
-- The A/C comparison requires different options.
def cycle : CNF Nat := frame ++
  across 0 1 (· != ·) ++ across 1 2 (· != ·) ++ across 0 2 (· == ·)

def agreeingCycle : CNF Nat := frame ++
  across 0 1 (· != ·) ++ across 1 2 (· != ·) ++ across 0 2 (· != ·)

theorem cycle_all_supported : step (build cycle) groups = groups := by decide +kernel

theorem cycle_declines : settle cycle groups = none := by
  rw [settle,close,Function.iterate_fixed cycle_all_supported]
  decide +kernel

private theorem picked {a : Nat → Bool} {g : Nat} (hit : Hits (block g) a) :
    ∃ i ∈ labels,a (key g i) = true := by
  obtain ⟨p,hp,h⟩ := hit
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact ⟨i,hi,h⟩

theorem cycle_unsatisfiable :
    ¬ ∃ a : Nat → Bool,CNF.eval a cycle = true ∧ ∀ xs ∈ groups,Hits xs a := by
  rintro ⟨a,ha,hit⟩
  obtain ⟨i,hi,ai⟩ := picked (hit (block 0) (by simp [groups]))
  obtain ⟨j,hj,aj⟩ := picked (hit (block 1) (by simp [groups]))
  obtain ⟨k,hk,ak⟩ := picked (hit (block 2) (by simp [groups]))
  have impossible {x y : Nat} (row : noBoth x y ∈ cycle) (first : a x = true) (second : a y = true) : False := by
    have ok := (CNF.eval_eq_true_iff ..).mp ha _ row
    simp [noBoth,Clause.eval_cons,Literal.eval,first,second] at ok
  have eqAB : i = j := by
    by_contra ne
    have found : noBoth (key 0 i) (key 1 j) ∈ across 0 1 (· != ·) := across_mem hi hj (by simp [ne])
    exact impossible (by simp only [cycle,List.mem_append]; tauto) ai aj
  have eqBC : j = k := by
    by_contra ne
    have found : noBoth (key 1 j) (key 2 k) ∈ across 1 2 (· != ·) := across_mem hj hk (by simp [ne])
    exact impossible (by simp only [cycle,List.mem_append]; tauto) aj ak
  have eqAC := eqAB.trans eqBC
  have found : noBoth (key 0 i) (key 2 k) ∈ across 0 2 (· == ·) := across_mem hi hk (by simp [eqAC])
  exact impossible (by simp only [cycle,List.mem_append]; tauto) ai ak

theorem previous_overlap_decided :
    finish ExclusiveRows.Replay.overlapFrame (ExclusiveRows.Replay.wideOn 1) = some true := by
  decide +kernel

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSupport.Replay
