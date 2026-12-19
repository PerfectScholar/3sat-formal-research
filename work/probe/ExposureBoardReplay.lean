import ResidualBorrowedCoverExposureBoard

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Board.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding (Mode)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed (recognize relation checks)

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

def jobAt (v r key : Nat) : Job := (v,rowKey r,rowKey key)

def twoBlockJobs (n : Nat) : List Job :=
  (List.range n).map (fun i => jobAt (i+1) 0 (i+100)) ++
    (List.range n).map (fun i => jobAt (i+20) 1 (i+200))

def cyclicPairs : Query :=
  ([[(1,false),(20,false)],[(2,false),(21,false)],[(3,false),(22,false)],
    [(1,false),(21,false)],[(2,false),(22,false)],[(3,false),(20,false)]],([0,1],twoBlockJobs 3))

def crossingFive : Query :=
  ((List.range 5).map fun i => [(i+1,false),(i+20,false)],([0,1],twoBlockJobs 5))

def emptyAndFive : Query := (crossingFive.1,([0,1,2],crossingFive.2.2))

def indexedCyclic := square cyclicPairs.1 (menusOf (collect cyclicPairs))

#eval (collect cyclicPairs).map (fun e => (e.1,e.2.map fun m => m.map (List.map Prod.fst)))
#eval relation indexedCyclic 0 1
#eval recognize indexedCyclic
#eval solveBoard cyclicPairs
#eval (collect crossingFive).map (fun e => (e.1,e.2.map List.length))
#eval solveBoard emptyAndFive
#eval solveFormula [[(1,true),(2,true)]]

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Board.Controls
