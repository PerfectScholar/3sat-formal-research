import ResidualGuardedLayerBankBranchComponentFamily
import ResidualGuardedLayerBankBranchConflictControls

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 5000000

theorem previous_pair_at_one (flipped : Bool) :
    checked 1 (source (Board.Controls.fixture flipped),Board.Controls.fixture flipped) = some true := by
  cases flipped <;> decide +kernel

def dependent (allows : Bool) : Query :=
  ([],[[[(0,true)],[(1,true)]],[[(0,false)]],[[(1,allows)]]])

def withoutJointPlan (allows : Bool) : Query := ([],(dependent allows).2.drop 1)

theorem same_supports : (scopes (dependent false)).map (List.map Prod.fst) =
    (scopes (dependent true)).map (List.map Prod.fst) := rfl

theorem binary_graph_splits (allows : Bool) :
    (ClosedComponentSqueeze.components (board (normalize (dependent allows)))).length = 2 := by
  cases allows <;> decide +kernel

theorem plan_graph_stays_joined (allows : Bool) : (groups (normalize (dependent allows))).length = 1 := by
  cases allows <;> decide +kernel

theorem dropping_joint_accepts_both (allows : Bool) :
    solve 0 (withoutJointPlan allows) = some true := by
  cases allows <;> decide +kernel

theorem keeping_joint_distinguishes (allows : Bool) :
    checked 2 (source (dependent allows),dependent allows) = some allows := by
  cases allows <;> decide +kernel

theorem raw_answers (allows : Bool) : (source (dependent allows)).Satisfiable ↔ allows = true :=
  (checked_exact (keeping_joint_distinguishes allows)).symm

def oneRejected : Query := ([[(10,true)],Family.exteriorRow 0],[[[(10,false)]],[Family.guardTerm 0]])

theorem independent_rejection : none ∈ answers 0 (normalize oneRejected) ∧
    some false ∈ answers 0 (normalize oneRejected) ∧ Board.solve 0 oneRejected = none ∧
    checked 0 (source oneRejected,oneRejected) = some false := by decide +kernel

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Controls
