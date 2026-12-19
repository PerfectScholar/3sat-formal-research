import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedSolver
import ResidualCyclicWindowAffineDirectedCapacityBorrowedControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def throughHidden : CNF Nat := [[(0,false),(1,true)],[(1,false),(2,true)]]

def exposedEnds : CNF Nat := [[(0,true)],[(2,false)]]

theorem separate_live :
    (GuardImplicationTable.build throughHidden).1 = false ∧
      (GuardImplicationTable.build exposedEnds).1 = false := by decide +kernel

theorem combined_conflict :
    detectsConflict (GuardImplicationTable.build throughHidden) exposedEnds = true := by decide +kernel

theorem hidden_name_excluded :
    (overlay (GuardImplicationTable.build throughHidden) exposedEnds).1 =
      [(0,false),(0,true),(2,false),(2,true)] := by decide +kernel

theorem empty_and_fresh :
    detectsConflict (GuardImplicationTable.build throughHidden) [[]] = true ∧
    detectsConflict (GuardImplicationTable.build ([[]] : CNF Nat)) [] = true ∧
    detectsConflict (GuardImplicationTable.build throughHidden) [[(1000003,true)]] = false :=
  by decide +kernel

#print axioms separate_live
#print axioms combined_conflict
#print axioms hidden_name_excluded
#print axioms empty_and_fresh

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Controls
