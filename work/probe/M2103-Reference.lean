import ResidualSeedAutarkyCompactRegionalLocksControls

open Cslib.Logic.PL
open CanonicalResidual
open SeedAutarky.Compact (frame)
open SeedAutarky.Compact.Paired.CoverSearch (plan)
open SeedAutarky.Compact.Paired.RegionalProjection.Partial.Controls (naeAt uneven)
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoTerminal (localRows)

def tied : CNF Nat := naeAt 0 ++ naeAt 3 ++
    [[(0,false),(3,true)],[(0,true),(3,false)],
     [(1,false),(4,true)],[(1,true),(4,false)],
     [(2,false),(5,true)],[(2,true),(5,false)]]

def profile (f : CNF Nat) :=
  let p := partition (frame f)
  (sourceRegions p.2).map fun b =>
    let ports := boundary p.1.distinctVars b
    let body := localRows p.2 b
    (b,ports,(plan 1 body).map List.length,BinaryCoreSummary.exactCheck body ports)

#eval profile tied
#eval profile uneven
