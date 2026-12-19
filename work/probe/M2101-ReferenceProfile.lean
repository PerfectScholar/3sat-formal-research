import ResidualSeedAutarkyCompactRegionalProjection
import ResidualConditionalHornRegional
import ResidualSeedAutarkyCompactCoverSearchControls

open Cslib.Logic.PL
open CanonicalResidual
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions boundary)
open SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain hiding regions
open SeedAutarky.Compact (frame)
open SeedAutarky.Compact.Paired.RegionalProjection (package)
open SeedAutarky.Compact.Paired.Controls (joined)
open SeedAutarky.Compact.Paired.CoverSearch.Controls (thriceNAE twiceParity)

open SeedAutarky.Compact.Paired.CoverSearch (plan)
def referenceProfile (f : CNF Nat) :=
  let p := partition (frame f)
  (regions p.2).map fun b =>
    let ports := boundary p.1.distinctVars b
    let body := TwoTerminal.localRows p.2 b
    (b.length,ports.length,(plan 1 body).map List.length,BinaryCoreSummary.exactCheck body ports)
#eval referenceProfile joined
#eval referenceProfile thriceNAE
