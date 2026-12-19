import ResidualSeedAutarkyCompactFrozenRails
import ResidualSeedAutarkyCompactBitPivotControls

open Cslib.Logic.PL CanonicalResidual
open SeedAutarky.Compact
open SingleRail.Controls (branching)
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

def seed : CNF Nat := [[(0,false)],[(0,true),(1,true),(2,true)],[(1,false),(2,false)]]
def twins : CNF Nat := seed ++ seed.relabel (· + 3) ++ [[(0,false),(3,false)]]
def linked : CNF Nat := twins ++ [[(1,false),(4,true)]]
def g (f : CNF Nat) := RailAlias.reduced (SingleRail.prepare f).1 (SingleRail.prepare f).2

def profile (f : CNF Nat) :=
  let raw := g f
  let port := FrozenRails.frozen raw
  let h := FrozenRails.payload raw
  let ps := parts h
  (raw.numVars,(parts raw).length,port,h.numVars,ps.map (fun q =>
     (q.length,(sourceRegions (partition q).2).length,(BitPivot.direct (partition q)).map List.length)))

#eval profile twins
#eval profile linked
#eval g twins
#eval FrozenRails.payload (g twins)
