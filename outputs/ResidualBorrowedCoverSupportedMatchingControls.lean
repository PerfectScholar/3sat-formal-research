import ResidualBorrowedCoverSupportedMatchingSolver
import ResidualBorrowedCoverHornBoundary

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 19000
set_option maxHeartbeats 2200000

private def negative (pairs : List (Nat × Nat)) : Rows :=
  pairs.map fun (x,y) => [(x,false),(y,false)]

def tight : Rows :=
  Oriented.exclusiveGroup [1,2,3] ++ Oriented.exclusiveGroup [4,5,6] ++
  Oriented.exclusiveGroup [7,8,9] ++ Oriented.exclusiveGroup [10,11,12] ++
  negative [(1,4),(2,5),(3,6),(1,7),(4,7),(2,10),(5,10),(7,10)]

def loose : Rows := tight.filter (· != [(3,false),(6,false)])

private def modelFound (f : Rows) : Bool := ((solve f).getD none).isSome

private def selectedTwo (f : Rows) : Option (Job × Job) := do
  let a ← (catalogue f).find? (fun j => j.1 == 7)
  let b ← (catalogue f).find? (fun j => j.1 == 10)
  return (a,b)

private def eachAlone (f : Rows) : Bool :=
  (selectedTwo f).any fun (a,b) =>
    coSupports (domains f).length (catalogue f) (a.2,a.2) &&
      coSupports (domains f).length (catalogue f) (b.2,b.2)

private def together (f : Rows) : Bool :=
  (selectedTwo f).any fun (a,b) =>
    coSupports (domains f).length (catalogue f) (a.2,b.2)

set_option maxHeartbeats 0 in
theorem tight_pair_redundant :
    ready tight = false ∧
      (forbiddenPins (collisions tight) (catalogue tight)).length = 2 ∧
      eachAlone tight = true ∧ together tight = false ∧ modelFound tight = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem loose_pair_escapes :
    eachAlone loose = true ∧ together loose = true ∧ solve loose = none ∧
      loose.eval (fun v => [3,6,8,11].contains v) = true := by
  decide +kernel

#print axioms tight_pair_redundant
#print axioms loose_pair_escapes

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching
