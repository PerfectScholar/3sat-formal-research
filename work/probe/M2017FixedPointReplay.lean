import ResidualBorrowedSeparatedPairSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated

def fixedPointReplay : Rows :=
  [[(1,false),(20,true)],
    [(2,false),(20,true)],
    [(3,false),(20,true)],
    [(20,false),(4,false)],
    [(20,false),(6,false)],
    [(11,false),(21,true)],
    [(12,false),(21,true)],
    [(13,false),(21,true)],
    [(21,false),(14,false)],
    [(21,false),(15,false)],
    [(21,false),(16,false)],
    [(1,false),(4,false),(22,true)],
    [(12,false),(14,false),(22,true)],
    [(3,false),(4,false),(22,true)],
    [(11,false),(12,true),(2,false)],
    [(11,true),(5,true),(14,false)],
    [(3,true),(6,false),(15,true)],
    [(16,true),(3,false),(5,true)],
    [(13,false),(14,false),(12,true)],
    [(12,false),(16,true),(5,false)],
    [(22,false),(13,true),(4,false)],
    [(3,true),(14,true),(16,false)],
    [(3,false),(12,false),(2,true)],
    [(15,false),(3,true),(4,true)],
    [(2,false),(1,true),(11,true)],
    [(11,false),(16,true),(6,true)],
    [(15,true),(13,false),(1,false)]]

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

def legacyAtFixed (f : Rows) : Option Bool :=
  if binaryReady f then some (TwoSAT.solve f) else Reachable.tryCNF 0 0 f

theorem legacyAtFixed_exact (f : Rows) (fixed : nextBlock f = none) :
    Pairs.tryRaw 0 0 f = legacyAtFixed f := by
  have stable (k : Nat) : blockStep^[k] f = f := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [Function.iterate_succ_apply,blockStep,fixed,Option.getD_none] using ih
  simp [Pairs.tryRaw,legacyAtFixed,blockClose,stable]

#eval let reduced := expandedClose fixedPointReplay
  (fixedPointReplay.length,
  (BoundedElimination.next fixedPointReplay).isNone,
  (nextPair fixedPointReplay).isNone,
  legacyAtFixed fixedPointReplay,
  (attemptSplit fixedPointReplay 20 21).map List.length,
  reduced.length,
  if binaryReady reduced then some (TwoSAT.solve reduced) else Reachable.tryCNF 0 0 reduced)

#print axioms legacyAtFixed_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated
