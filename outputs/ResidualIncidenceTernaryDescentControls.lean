import ResidualIncidenceTernaryDescentNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.WidthDescent.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 1550000

def pressure : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(2,true)],[(0,true),(3,true)],[(0,true),(4,true)],
   [(0,false),(5,true)],[(0,false),(6,true)],[(0,true),(5,true),(6,true)]]

def blocked : CNF Nat := pressure ++ [[(5,false)],[(6,false)]]

theorem normalized_predecessor_abstains :
    solveNormalized pressure = none ∧ solveNormalized blocked = none := by decide +kernel

theorem total_row_gate_rejects :
    (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.candidate pressure 0).length = 9 ∧ CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.attempt pressure 0 = none := by
  decide +kernel

theorem ternary_gate_accepts :
    (offer pressure 0).isSome = true ∧ (project pressure 0).length = 9 ∧
      wideCount pressure = 1 ∧ wideCount (project pressure 0) = 0 ∧ close pressure = project pressure 0 := by
  decide +kernel


private theorem pressure_width : ∀ r ∈ close pressure,r.length ≤ 3 := by
  intro r hr
  have tested : (close pressure).all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tested r hr)

private theorem blocked_width : ∀ r ∈ close blocked,r.length ≤ 3 := by
  intro r hr
  have tested : (close blocked).all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tested r hr)

private theorem pressure_ready : ∀ r ∈ SingletonScope.normalize (close pressure), r.length ≤ 2 := by
  intro r hr
  have tested : (SingletonScope.normalize (close pressure)).all (fun r => decide (r.length ≤ 2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tested r hr)

private theorem blocked_ready : ∀ r ∈ SingletonScope.normalize (close blocked), r.length ≤ 2 := by
  intro r hr
  have tested : (SingletonScope.normalize (close blocked)).all (fun r => decide (r.length ≤ 2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tested r hr)

private theorem pressure_sat : pressure ∈ ThreeSAT := by
  refine ⟨?_,⟨fun _ => true,by decide +kernel⟩⟩
  intro r hr
  have tested : pressure.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tested r hr)

private theorem blocked_unsat : blocked ∉ ThreeSAT := by
  rintro ⟨_,a,holds⟩
  cases a0 : a 0 <;> cases a5 : a 5 <;> cases a6 : a 6 <;>
    simp [blocked,pressure,CNF.eval_cons,Clause.eval_cons,Literal.eval,a0,a5,a6] at holds


private theorem ready_after_close {f : CNF Nat} (width : ∀ r ∈ close f,r.length ≤ 3)
    (ready : ∀ r ∈ SingletonScope.normalize (close f),r.length ≤ 2) : (solve f).isSome = true := by
  have seen := (normalized_decides_exact width).mpr ready
  unfold solve
  cases solveNormalized f <;> first | exact seen | rfl

theorem growing_projection_solves_sat : solve pressure = some true := by
  have decided : (solve pressure).isSome = true :=
    ready_after_close pressure_width pressure_ready
  cases result : solve pressure with
  | none => simp [result] at decided
  | some b => rw [(solve_exact result).mpr pressure_sat]

theorem growing_projection_solves_unsat : solve blocked = some false := by
  have decided : (solve blocked).isSome = true :=
    ready_after_close blocked_width blocked_ready
  cases result : solve blocked with
  | none => simp [result] at decided
  | some b =>
    have never : ¬ b = true := fun hit => blocked_unsat ((solve_exact result).mp hit)
    rw [Bool.eq_false_of_not_eq_true never]

#print axioms normalized_predecessor_abstains
#print axioms total_row_gate_rejects
#print axioms ternary_gate_accepts
#print axioms growing_projection_solves_sat
#print axioms growing_projection_solves_unsat

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.WidthDescent.Controls
