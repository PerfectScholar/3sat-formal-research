import ResidualSeedAutarkyCompactSingleRailScan
import ResidualSeedAutarkyCompactRailAliasControls

open Cslib.Logic.PL
open CanonicalResidual
open AutarkyWidth (rail)
open SeedAutarky.Compact
open SeedAutarky.Compact.Paired.RegionalProjection.Partial.Controls (naeAt)
open SeedAutarky.Compact.Paired.RegionalProjection.Release.Controls (tied)
open SeedAutarky.Compact.RailAlias (readBinary equalRails testPair changed reduced)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

def forcedCopies : CNF Nat :=
  [[(0,false)],[(0,true),(2,true)],[(2,false),(3,true)],[(3,false),(2,true)],
   [(1,false)],[(1,true),(4,true)],[(4,false),(5,true)],[(5,false),(4,true)]]

def side (o : SeedAutarky.Compact.Oracle)
    (u v : Nat) : Bool :=
  equalRails o (rail (u,true)) (rail (v,true)) &&
    !testPair o u v false && !testPair o u v true

def oneSided (f : CNF Nat) :=
  let g := SeedAutarky.Compact.frame f
  let o := readBinary g
  f.distinctVars.flatMap fun u => f.distinctVars.filterMap fun v =>
    if u < v && side o u v then some (u,v,ClauseMinimum.live o (rail (u,true),true)) else none

def profile (f : CNF Nat) :=
  let g := SeedAutarky.Compact.frame f
  let p := RailAlias.prepare f
  let one := SingleRail.moves g
  (g.numVars,(reduced p.1 p.2).numVars,(reduced g one).numVars,
    RailAlias.admits p && RailAlias.ready p,RailAlias.admits (g,one) && RailAlias.ready (g,one),oneSided f)


open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions

def balanced : CNF Nat :=
  [[(0,false)],[(1,false)],
   [(0,true),(2,true),(3,true)],[(1,true),(2,true),(3,true)],
   [(2,false),(4,true)],[(3,false),(4,true)],
   [(4,false),(2,true),(3,true)]]

def layout (f : CNF Nat) :=
  let g := SeedAutarky.Compact.frame f
  let h := reduced g (SingleRail.moves g)
  let p := partition h
  (h,(sourceRegions p.2).map fun r =>
    (r,boundary p.1.distinctVars r,(Paired.CoverSearch.plan 1 (TwoTerminal.localRows p.2 r)).map List.length))

#eval layout balanced
#eval layout (balanced ++ [[(2,false),(3,false),(4,true)]])
#eval profile (balanced ++ [[(2,false),(3,false),(4,true)]])
#eval profile [[(0,false)],[(1,false)],[(0,true),(2,true),(3,true)],[(1,true),(2,true),(3,true)],
  [(2,false),(4,true)],[(3,false),(4,true)],[(4,false),(2,true),(3,true)],[(2,false),(3,false),(5,true)],
  [(5,false),(2,false),(3,false)]]
