import ResidualSeedAutarkyCompactBitPivotRegions
import ResidualSeedAutarkyCompactSingleRailControls

open Cslib.Logic.PL CanonicalResidual
open SeedAutarky.Compact
open SeedAutarky.Compact.SingleRail.Controls (branching)
open SeedAutarky.Compact.Paired.RegionalProjection (buildBank live fromSlices)
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions

def parts := partition (RailAlias.reduced (SingleRail.prepare branching).1 (SingleRail.prepare branching).2)
def region : List Nat := [3,6,8,5,10]
def body := TwoTerminal.localRows parts.2 region

#eval sourceRegions parts.2
#eval (BitPivot.pick body,(BitPivot.localPlan parts region).map List.length,
  (BitPivot.localPlan parts region).bind (fun bs => (fromSlices bs (boundary parts.1.distinctVars region)).map Prod.fst))
#eval (BitPivot.views parts).length
#eval ((BitPivot.views parts).map buildBank).any (fun bank => live bank 3)
#eval ((BitPivot.views (parts.1 ++ [[(6,false)],[(8,false)]],parts.2)).map buildBank).any (fun bank => live bank 3)
