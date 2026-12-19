import ResidualSeedAutarkyCompactRegionalBank
import ResidualConditionalHornGroupedAffineQuotientRecursionRegionalProjection

open Cslib.Logic.PL
open CanonicalResidual
open SeedAutarky.Compact (frame)
open SeedAutarky.Compact.Paired.CoverSearch (plan)
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoTerminal (localRows)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

def naeAt (i : Nat) : CNF Nat :=
  [[(i,true),(i+1,true),(i+2,true)],[(i,false),(i+1,false),(i+2,false)]]

def uneven : CNF Nat := naeAt 0 ++ naeAt 3 ++ naeAt 6 ++
  [[(0,true),(3,true)],[(1,true),(6,true)],[(2,false),(9,true)],[(2,true),(9,false)]]

def reference (f : CNF Nat) :=
  let p := partition (frame f)
  (sourceRegions p.2).map fun b =>
    let ports := boundary p.1.distinctVars b
    let body := localRows p.2 b
    (b,ports,(plan 1 body).map List.length,BinaryCoreSummary.exactCheck body ports)

#eval reference uneven
#eval (parts (frame uneven)).map (fun g => (plan 2 g).isSome)
#eval SeedAutarky.step uneven == uneven
#eval PureSweep.sweep uneven == uneven
