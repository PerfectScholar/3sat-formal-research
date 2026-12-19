
import ResidualCyclicWindowRelativeBinaryArmParityBridgeSolver
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeComponentsControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

def spanning (rhs : Bool) : State :=
  ([⟨[0,1,2],rhs⟩],[[(0,true)],[(1,false)],[(2,true)]])

theorem spanning_sat : Satisfiable (spanning false) := by
  let a (v : Nat) := ([0,2] : List Nat).contains v
  refine ⟨a,?_,by decide⟩
  intro e he
  have row : e = (⟨[0,1,2],false⟩ : Eqn) := List.mem_singleton.mp he
  subst e
  decide

theorem spanning_unsat : ¬ Satisfiable (spanning true) := by
  rintro ⟨a,affine,ordinary⟩
  have one (v : Nat) (value : Bool) (h : [(v,value)] ∈ (spanning true).2) : a v = value := by
    have lit := (CNF.eval_eq_true_iff ..).mp ordinary _ h
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using lit
  have a0 := one 0 true (by simp [spanning])
  have a1 := one 1 false (by simp [spanning])
  have a2 := one 2 true (by simp [spanning])
  have row := affine (⟨[0,1,2],true⟩ : Eqn) List.mem_cons_self
  change ([a 0,a 1,a 2] : List Bool).sum = true at row
  rw [a0,a1,a2] at row
  exact Bool.noConfusion row

theorem option_controls :
    verdict true [(some true,none),(none,some true)] = some true ∧
    verdict false [(some true,none),(none,some true)] = none ∧
    verdict true [(some true,some false),(some true,some false)] = some false ∧
    verdict true [(none,some false),(some true,some false)] = some false := by decide +kernel

def firstAnswer (cap : Nat) (s : State) : Option (List Nat × Bool × Nat × Bool) :=
  let q := Joint.normalized s
  (rowOrder q.1).findSome? fun e => (tryRow cap q e).map fun b =>
    (e.vars,e.rhs,supportCount e (Joint.groups (without q e)),b)

#print axioms spanning_sat
#print axioms spanning_unsat
#print axioms option_controls

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Controls
