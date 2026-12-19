import ResidualSeedAutarkyCompactFrozenRails
import ResidualSeedAutarkyCompactBitPivotControls

open Cslib.Logic.PL CanonicalResidual
open SeedAutarky.Compact
open SingleRail.Controls (branching)
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

def twins : CNF Nat := branching ++ branching.relabel (· + 5) ++ [[(0,false),(5,false)]]
def linked : CNF Nat := twins ++ [[(2,false),(7,true)]]
def g (f : CNF Nat) := RailAlias.reduced (SingleRail.prepare f).1 (SingleRail.prepare f).2

def profile (f : CNF Nat) :=
  let raw := g f
  let port := FrozenRails.frozen raw
  let h := FrozenRails.payload raw
  let ps := parts h
  (raw.numVars,(parts raw).length,port,h.numVars,ps.map (fun q =>
     (q.length,(sourceRegions (partition q).2).length,(BitPivot.direct (partition q)).map List.length)))

#eval ((parts twins).length,profile twins)
#eval ((parts linked).length,profile linked)
