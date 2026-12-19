import ResidualCyclicWindowAffineDirectedCapacityTransposedSolver
import ResidualCyclicWindowAffineDirectedCapacityCoverageControls
import ResidualAffineDemandGroundingBarrier

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Satisfiable)
open Signed.Coverage.Controls (closedWheel openedWheel)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def walk (centre first last : Lit) : List Lit → Equations
  | [] => [Signed.equation [centre,first,last]]
  | next :: rest => Signed.equation [centre,first,next] :: walk centre next last rest

private theorem edge_when_off {a : Nat → Bool} {centre x y : Lit}
    (off : Literal.eval a centre = false) (law : (Signed.equation [centre,x,y]).Holds a) :
    Literal.eval a x + Literal.eval a y = true := by
  have h := (Signed.equation_exact _ _).mp law
  simpa [off,Bool.add_eq_xor] using h

private theorem walk_sum {a : Nat → Bool} {centre : Lit} (off : Literal.eval a centre = false)
    (middle : List Lit) {first last : Lit} (laws : (walk centre first last middle).Holds a) :
    Literal.eval a first + Literal.eval a last = (List.replicate (middle.length+1) true).sum := by
  induction middle generalizing first with
  | nil => exact edge_when_off off (laws _ List.mem_cons_self)
  | cons next rest ih =>
    have edge := edge_when_off off (laws _ List.mem_cons_self)
    have tail := ih (first := next) (fun r used => laws r (List.mem_cons_of_mem _ used))
    have together : Literal.eval a first + Literal.eval a last =
        (Literal.eval a first + Literal.eval a next) + (Literal.eval a next + Literal.eval a last) := by
      cases Literal.eval a first <;> cases Literal.eval a next <;> cases Literal.eval a last <;> rfl
    rw [together,edge,tail]
    rfl

private theorem odd_sum (n : Nat) : (List.replicate n true).sum = decide (n % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.sum_cons,ih]
    by_cases h : n % 2 = 1
    · have no : n.succ % 2 ≠ 1 := by omega
      simp [h,no,Bool.add_eq_xor]
    · have yes : n.succ % 2 = 1 := by omega
      simp [h,yes,Bool.add_eq_xor]

theorem odd_closed_walk_forces_centre {a : Nat → Bool} {centre first : Lit}
    (middle : List Lit) (odd : (middle.length+1) % 2 = 1)
    (laws : (walk centre first first middle).Holds a) : Literal.eval a centre = true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  have total := walk_sum off middle laws
  rw [odd_sum,decide_eq_true odd] at total
  cases h : Literal.eval a first <;> simp [h,Bool.add_eq_xor] at total

theorem closed_control_impossible : ¬ Satisfiable closedWheel :=
  Signed.Coverage.Controls.closed_wheel_impossible

theorem open_control_satisfiable : Satisfiable openedWheel :=
  Signed.Coverage.Controls.opened_wheel_witness

abbrev triangleFreeCore : State := AffineHallDemands.DemandGrounding.Barrier.source

theorem triangle_free_core_impossible : ¬ Satisfiable triangleFreeCore :=
  AffineHallDemands.DemandGrounding.Barrier.mixed_unsatisfiable

#print axioms odd_closed_walk_forces_centre
#print axioms closed_control_impossible
#print axioms open_control_satisfiable
#print axioms triangle_free_core_impossible

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed.Controls
