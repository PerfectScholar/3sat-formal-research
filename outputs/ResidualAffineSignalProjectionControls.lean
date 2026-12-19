import ResidualAffineSignalProjection
import ResidualBooleanGateSharedTerminalControls

namespace CanonicalResidual.AffineSignalProjection

open Cslib.Logic.PL

set_option maxRecDepth 5800
set_option maxHeartbeats 1750000

private def leftSignal : Signal := [0,1]
private def rightSignal : Signal := [2,3]

private def eitherSignal : Request :=
  ([[(10,true),(11,true)]],[(10,⟨leftSignal,false⟩),(11,⟨rightSignal,false⟩)])

private def projectedEither : CNF Signal :=
  [[(leftSignal,true),(rightSignal,true)],[(rightSignal,true),(leftSignal,true)]]

theorem four_port_obstruction_has_signal_projection :
    project eitherSignal = some projectedEither := by decide +kernel

theorem four_port_projection_replays_joint_network
    (x : BooleanGateRigidity.SharedTerminal.Boundary) :
    projectedEither.eval (value fun n => if h : n < 4 then x ⟨n,h⟩ else false) = true ↔
      BooleanGateRigidity.SharedTerminal.network x := by
  rw [BooleanGateRigidity.SharedTerminal.network_projection_exact]
  unfold projectedEither leftSignal rightSignal BooleanGateRigidity.SharedTerminal.joined value
  simp only [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Bool.or_false,Bool.and_true,
    show (0 : Nat) < 4 by decide,show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide,show (3 : Nat) < 4 by decide,dite_true]
  change (((x 0 + (x 1 + 0) == true || x 2 + (x 3 + 0) == true) &&
      (x 2 + (x 3 + 0) == true || x 0 + (x 1 + 0) == true)) = true) ↔
    ((x 0 ^^ x 1) || (x 2 ^^ x 3)) = true
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  generalize x 3 = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private def sameSignalOppositePhases : Bindings :=
  [(10,⟨[1,0,4,4],false⟩),(11,⟨[0,1],true⟩)]

private def agreement : Request :=
  ([[(10,false),(11,true)],[(10,true),(11,false)]],sameSignalOppositePhases)

private def disagreement : Request :=
  ([[(10,false),(11,false)],[(10,true),(11,true)]],sameSignalOppositePhases)

theorem reordered_support_and_opposite_phases_share_one_signal :
    (groups sameSignalOppositePhases).length = 1 ∧
      (project agreement).map List.length = some 2 ∧ project disagreement = some [] := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem phase_comparison_changes_boundary_feasibility (a : Nat → Bool) :
    (¬ Boundary agreement a) ∧ Boundary disagreement a := by
  have positive := project_exact reordered_support_and_opposite_phases_share_one_signal.2.2 a
  have q : ∃ s : Signal,project agreement = some [[(s,true)],[(s,false)]] := by
    exact ⟨[1,0],by decide +kernel⟩
  obtain ⟨s,hm⟩ := q
  refine ⟨?_,positive.mp rfl⟩
  intro sat
  have hit := (project_exact hm a).mpr sat
  generalize value a s = b at hit
  cases b <;> simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at hit

theorem base_contradiction_is_retained_without_signals :
    project (([[]] : CNF Nat),[]) = some [[]] := by
  decide +kernel

end CanonicalResidual.AffineSignalProjection
