import ResidualSeedAutarkyCompactRegionalProjection
import ResidualConditionalHornRegional
import ResidualSeedAutarkyCompactCoverSearchControls

open Cslib.Logic.PL
open CanonicalResidual
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions boundary)
open SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain (TwoTerminal)
open SeedAutarky.Compact (frame)
open SeedAutarky.Compact.Paired.RegionalProjection (package)
open SeedAutarky.Compact.Paired.Controls (joined)
open SeedAutarky.Compact.Paired.CoverSearch.Controls (thriceNAE twiceParity)

def profile (g : CNF Nat) :=
  let p := partition (frame g)
  (regions p.2).map fun b =>
    let ports := boundary p.1.distinctVars b
    let body := TwoTerminal.localRows p.2 b
    (ports.length,(package body ports).map fun q => (q.1.length,q.2.length))

#eval profile joined
#eval profile thriceNAE
#eval profile twiceParity
