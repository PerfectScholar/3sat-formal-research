import ResidualBinaryTorsoTwoCutGuardsSweep

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope.GuardControls

open Cslib.Logic.PL
open CanonicalResidual.BinaryTorsoPath.TwoCut.Guards (attach screen)

def rejectingBody : Located := place (gadgetRows,0,1)

def acceptingBody : Located := place (controlRows,0,1)

theorem rejecting_control : (guarded rejectingBody false).Satisfiable ∧ ¬ (guarded rejectingBody true).Satisfiable := by
  refine ⟨equal_guard_sat _,fun bad => gadget_pinned_no ?_⟩
  exact (scoped_pinned_exact (gadgetRows,0,1) gadget_linear.1).mp ((different_guard_sat _).mp bad)

theorem accepting_control : (guarded acceptingBody false).Satisfiable ∧ (guarded acceptingBody true).Satisfiable := by
  exact ⟨equal_guard_sat _,(different_guard_sat _).mpr
    ((scoped_pinned_exact (controlRows,0,1) control_linear.1).mpr control_pinned_yes)⟩

theorem paired_geometry (arm : CNF Nat) :
    arm ∈ BinaryTorsoPath.TwoCut.arms (attach (asQuery rejectingBody) true) ↔
      arm ∈ BinaryTorsoPath.TwoCut.arms (attach (asQuery rejectingBody) false) :=
  (BinaryTorsoPath.TwoCut.Guards.arms_same _ true _).trans (BinaryTorsoPath.TwoCut.Guards.arms_same _ false _).symm

/-- info: ([], []) -/
#guard_msgs in
#eval ((BinaryTorsoPath.Articulation.Contraction.Sweep.run (screen (0,1) false)),
  (BinaryTorsoPath.Articulation.Contraction.Sweep.run (screen (0,1) true)))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope.GuardControls
