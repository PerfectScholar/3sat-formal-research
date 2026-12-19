import ResidualSeedAutarkyCompactRailAlias
import ResidualSeedAutarkyCompactRegionalReleaseControls
open Cslib.Logic.PL
open CanonicalResidual
open SeedAutarky.Compact (frame)
open SeedAutarky.Compact.RailAlias
open SeedAutarky.Compact.Paired.RegionalProjection.Partial.Controls (naeAt)
open SeedAutarky.Compact.Paired.RegionalProjection.Release.Controls (tied)
open SeedAutarky.Compact.Paired.CoverSearch (plan)
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoTerminal (localRows)

def oppositeTied : CNF Nat := naeAt 0 ++ naeAt 3 ++
    [[(0,true),(3,true)],[(0,false),(3,false)],
     [(1,true),(4,true)],[(1,false),(4,false)],
     [(2,true),(5,true)],[(2,false),(5,false)]]

def profile (f : CNF Nat) :=
  let g := SeedAutarky.Compact.frame f
  let table := moves f.distinctVars g
  let h := reduced g table
  let p := partition h
  (g.numVars,h.numVars,table,(sourceRegions p.2).map fun b =>
    (b,boundary p.1.distinctVars b,(plan 1 (localRows p.2 b)).map List.length))

#eval profile tied
#eval profile oppositeTied
