import ResidualSeedAutarkyCompactGuardedRegionsQuery

open Cslib.Logic.PL CanonicalResidual
open CanonicalResidual.SeedAutarky.Compact
open ConditionalHornPairs.Regional (Parts)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open PinSummary.ExteriorScope
open Paired.RegionalProjection (fromSlices)

def exampleParts : Parts :=
  ([[(0,true),(2,false)],[(0,false),(3,false)],
    [(0,true),(5,false)],[(0,false),(6,false)],[(1,false),(4,true)],[(6,false),(7,true)]],
   [[(1,false),(2,true),(3,true)],[(4,false),(5,true),(6,true)]])

def removedGuard : Parts :=
  ([[(0,true),(2,false)],[(0,false),(3,false)],
    [(0,true),(5,false)],[(1,false),(4,true)],[(6,false),(7,true)]],exampleParts.2)

def guardedPlanSizes (p : Parts) :=
  let o := (p.1,GuardImplicationTable.build p.1)
  (GuardedRegions.cache p).map fun ms =>
    ((GuardedRegions.both o ms 0).map List.length,
      (GuardedRegions.both o ms 0).map fun qs => GuardedRegions.hit qs 1)

#eval sourceRegions exampleParts.2
#eval (sourceRegions exampleParts.2).map fun b =>
  (b,boundary exampleParts.1.distinctVars b,
    (BitPivot.localPlan exampleParts b).map fun fs => (fromSlices fs (boundary exampleParts.1.distinctVars b)).isSome)
#eval guardedPlanSizes exampleParts
#eval guardedPlanSizes removedGuard
#eval (GuardedRegions.attempt exampleParts).map (fun qs => (qs.length,GuardedRegions.hit qs 1))
