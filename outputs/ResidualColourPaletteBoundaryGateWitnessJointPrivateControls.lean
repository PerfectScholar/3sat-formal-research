import ResidualColourPaletteBoundaryGateWitnessJointPrivateHardness
import ResidualColourPaletteBoundaryGateWitnessPrivateBlockersControls

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Controls

open Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)
open TwoWay.Controls (lit)
open PrivateBlockers.Controls (gapRows gapBase)

set_option maxRecDepth 13000
set_option maxHeartbeats 2300000

def gap : Problem := (gapBase,gapRows,lit 0,lit 1,lit 2)
def loosened : Problem := ([],gapRows,lit 0,lit 1,lit 2)
def gapPrivate : RowPair := ([lit 1,lit 3],[lit 2,lit 4])

theorem gap_old_scan : mayNeedBoth (build gapBase,gapRows,lit 0,lit 1,lit 2) = true :=
  PrivateBlockers.Controls.individually_served

theorem gap_private_unique : pairs gap = [gapPrivate] := by decide

theorem gap_residual :
    residual ((frame gap).2,gapPrivate) = [[lit 5],[lit 6]] := by decide +kernel

theorem loosened_same_residual :
    residual ((frame loosened).2,gapPrivate) = residual ((frame gap).2,gapPrivate) := by
  rw [gap_residual]
  decide +kernel

theorem gap_refuted : answer gap = some false := by decide +kernel

theorem loosened_accepted : answer loosened = some true := by decide +kernel

theorem gap_refuted_exact : ¬ ExistsJoint gap := by
  have thin : Binary gap.1 := by
    intro r hr
    simp [gap,gapBase] at hr
    subst r
    decide
  exact fun exists_ => Bool.false_ne_true ((answer_exact thin gap_refuted).mpr exists_)

theorem loosened_accepted_exact : ExistsJoint loosened :=
  (answer_exact (by simp [loosened,Binary]) loosened_accepted).mp rfl

def source : CNF Nat := [[(0,true),(1,true),(2,true)]]

theorem wider_source_remains :
    answer (Hardness.hardProblem source) = none := by decide +kernel

theorem wider_source_joint :
    ExistsJoint (Hardness.hardProblem source) := by
  have shape : source.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide)
  exact (Hardness.hard_joint_exact shape).mpr ⟨fun _ => true,by decide⟩

theorem wider_original_sat : (Hardness.original source).Satisfiable :=
  Hardness.original_sat _

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Controls
