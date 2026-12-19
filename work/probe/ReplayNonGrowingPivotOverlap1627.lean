import ResidualNonGrowingPivotOverlapSaturation
import ResidualOneTerminalBatch

namespace CanonicalResidual.NonGrowingPivot.Overlap.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

def seed : Anchor := ((0,true),(1,true),(2,true))

def single : CNF Nat := packet seed (3,true)

def shared : CNF Nat := single ++ other seed (4,true)

def flipped : CNF Nat := single ++ other seed (4,false)

def oppositeSameName : CNF Nat := single ++ other seed (3,false)

private def renamed (v : Nat) : Nat := 83 - 6*v

def noisy : CNF Nat := CNF.relabel renamed (flipped.reverse.map List.reverse)

#eval (pick shared, pick flipped, pick oppositeSameName, pick noisy)
#eval ((step shared).length, (step flipped).length, (step oppositeSameName).length, (step noisy).length)

theorem single_control :
    NonGrowingPivot.pick (normalize single) = none ∧ OneTerminalBatch.run 3 single = [] ∧
      pick single = none := by
  decide +kernel

theorem shared_escapes_previous_passes :
    NonGrowingPivot.pick (normalize shared) = none ∧ OneTerminalBatch.run 3 shared = shared := by
  decide +kernel

theorem shared_contracts :
    pick shared = some ((3,true),(4,true)) ∧ step shared = normalize single := by
  decide +kernel

theorem signed_contracts :
    pick flipped = some ((3,true),(4,false)) ∧ step flipped = normalize single := by
  decide +kernel

theorem reordered_contracts : (step noisy).length = 8 ∧ noisy.length = 14 := by
  decide +kernel

theorem same_name_contradiction :
    NonGrowingPivot.pick (normalize oppositeSameName) = none ∧
      step oppositeSameName = [[]] := by
  decide +kernel

theorem same_name_unsatisfiable : ¬ oppositeSameName.Satisfiable := by
  intro model
  have accepted := (step_sat oppositeSameName).mpr model
  rw [same_name_contradiction.2] at accepted
  obtain ⟨_,bad⟩ := accepted
  exact Bool.noConfusion bad

def threeTails : CNF Nat := shared ++ other seed (5,true)

theorem repeated_overlap :
    threeTails.length = 20 ∧ (advance (normalize threeTails)).length = 14 ∧
      (saturate threeTails).length = 8 := by
  decide +kernel

end CanonicalResidual.NonGrowingPivot.Overlap.Replay
