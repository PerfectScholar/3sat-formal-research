import ResidualPairPrefixRefuteDiscover
import ResidualPairEraseSemanticHardnessControls

namespace CanonicalResidual.PairPrefixRefute.Controls

open Cslib.Logic.PL
open PairEraseSemantic

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private def zRow : Clause Nat := [(2,true)]

theorem prior_control_recovered :
    safe 2 (raw emptyCube,pair) = true ∧ safe 2 (raw liveCube,pair) = false := by
  decide +kernel

theorem no_root_conflict : closes 2 (guarded emptyCube) [] = false := by
  apply Bool.eq_false_of_not_eq_true
  intro closed
  have hit := closes_sound closed (guarded_sat_when_on emptyCube)
  simp at hit

theorem common_prefix_closes : closes 2 (guarded emptyCube) zRow = true := by
  decide +kernel

private def banks (copies : Nat) : List (CNF Nat) :=
  let rows := List.replicate copies zRow
  [rows,rows,rows,rows]

theorem shared_prefix_cost (copies : Nat) :
    calls 2 4 (guarded emptyCube,banks copies,[]) = 1 + copies ∧
    JointPhaseCover.tupleCount 4 (banks copies) = copies^4 := by
  constructor
  · have cost :
        calls 2 3 (guarded emptyCube,(banks copies).tail,zRow) = 1 :=
      calls_at_closed_prefix 2 3 _ common_prefix_closes
    rw [calls,no_root_conflict]
    simp only [Bool.false_eq_true,ite_false]
    change 1 + ((List.replicate copies zRow).map (fun r =>
      calls 2 3 (guarded emptyCube,(banks copies).tail,r))).sum = 1 + copies
    rw [List.map_replicate,cost]
    simp
  · simp [banks,JointPhaseCover.tupleCount]
    ring

private def otherPair : Nat × Nat := (30,31)

private def twin : CNF Nat :=
  [[(30,false),(31,false),(2,true)],[(30,false),(31,true),(2,true)],
   [(30,true),(31,false),(2,true)],[(30,true),(31,true),(2,true)]]

private def control (source : CNF Nat) : CNF Nat := raw source ++ twin
private def paired : Picks := [pair,otherPair]

theorem individually_accepted :
    safe 2 (control emptyCube,pair) = true ∧ safe 2 (control emptyCube,otherPair) = true ∧
    safe 2 (control liveCube,pair) = true ∧ safe 2 (control liveCube,otherPair) = true := by
  decide +kernel

theorem both_batch_outcomes :
    batchReady 2 (control emptyCube) paired = true ∧
    batchReady 2 (control liveCube) paired = false := by
  decide +kernel

theorem batch_reduces_the_passing_case :
    batch 2 (control emptyCube) paired = guarded emptyCube ∧
    batch 2 (control liveCube) paired = control liveCube := by
  decide +kernel

private def offGate (v : Nat) : Bool :=
  if v = 2 then false else
    if v % 2 = 0 then true else !(read (liveCube.getD ((v-3)/2) []) 0).eval (fun _ => true)

theorem rejected_batch_loses_projection :
    (retained (control liveCube) paired).eval offGate = true ∧
    ¬ ∃ b : Nat → Bool, (control liveCube).eval b = true ∧
      (∀ v, v ∉ scope paired → b v = offGate v) := by
  have outside : (retained (control liveCube) paired).eval offGate = true := by decide +kernel
  refine ⟨outside,?_⟩
  rintro ⟨b,model,agree⟩
  have forced : b 2 = true := by
    have original : (raw liveCube).eval b = true := by
      unfold control at model
      rw [CNF.eval_append] at model
      exact (Bool.and_eq_true_iff.mp model).1
    rw [raw,CNF.eval_append,local_eval] at original
    exact (Bool.and_eq_true_iff.mp original).1
  have preserved : b 2 = false := (agree 2 (by decide +kernel)).trans (by decide +kernel)
  simp [preserved] at forced

private def small : CNF Nat := localBlock ++ [[(2,true),(3,true)],[(2,true),(3,false)]]

theorem auto_removes_an_incident_block :
    PairCoveredErase.safe (small,pair) = false ∧ safe 0 (small,pair) = true ∧
      (reduce 0 small).length < small.length := by
  decide +kernel

end CanonicalResidual.PairPrefixRefute.Controls
