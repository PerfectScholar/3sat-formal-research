import ResidualCyclicWindowAffineDirectedCapacityCoverageNative
import ResidualWidePairCapacityColourReplay

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage.Controls

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open AffineAbsorption (State)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility
open ColourApexFold (Graph)
open ColourApexFold.SquareParityPadding (Loopless Scoped)

set_option maxRecDepth 18000
set_option maxHeartbeats 3900000

abbrev wheel := WidePairSupport.Capacity.ColourImages.Replay.wheel

def openRim : Graph := (wheel.1,wheel.2.filter (· != (4,0)))

def closedWheel : State := ObservedColour.state wheel

def openedWheel : State := ObservedColour.state openRim

theorem closed_wheel_admitted : Admitted closedWheel := graph_admitted wheel

theorem opened_wheel_admitted : Admitted openedWheel := graph_admitted openRim

private theorem wheel_loopless : Loopless wheel := by
  have checked : wheel.2.all (fun e => e.1 != e.2) = true := by decide +kernel
  exact fun e used => bne_iff_ne.mp (List.all_eq_true.mp checked e used)

private theorem wheel_scoped : Scoped wheel := by
  have checked : wheel.2.all (fun e => wheel.1.contains e.1 && wheel.1.contains e.2) = true :=
    by decide +kernel
  intro e used
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked e used)
  exact ⟨List.contains_iff_mem.mp left,List.contains_iff_mem.mp right⟩

theorem closed_wheel_impossible : ¬ Satisfiable closedWheel := by
  intro model
  have paint := (ObservedColour.scoped_state_models wheel_scoped).mp model
  exact WidePairSupport.Capacity.ColourImages.Replay.wheel_unsat
    ((GuardPathProjection.ChoiceColourFrame.raw_exact wheel_loopless).mpr paint)

def openedModel (n : Nat) : Bool := [0,4,6,10,12,17].contains n

theorem opened_wheel_witness : Satisfiable openedWheel :=
  ⟨openedModel,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

theorem wheel_materializations_separate :
    materialize openedWheel ∈ ThreeSAT ∧ materialize closedWheel ∉ ThreeSAT :=
  ⟨(materialize_exact _).mpr ⟨opened_wheel_admitted,opened_wheel_witness⟩,
    fun hit => closed_wheel_impossible ((materialize_exact _).mp hit).2⟩

#print axioms closed_wheel_admitted
#print axioms opened_wheel_admitted
#print axioms closed_wheel_impossible
#print axioms opened_wheel_witness
#print axioms wheel_materializations_separate

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage.Controls
