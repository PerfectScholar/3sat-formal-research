import ResidualAffineObservationComponentsNative

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ObservationComponents.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineClauseVolume (Query)
open AffineClauseLearning (pin)
open AffineObservationRank (coordinates)
open AffineObservationRank.Components (pieces tidy)
open CanonicalResidual.PinSummary.ExteriorScope
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 8000000
set_option maxRecDepth 19500

private def bridge (value : Bool) : Query :=
  ([pin (9,value)],[[(0,true),(1,true)],[(2,true),(3,true)],[(0,false),(2,false),(9,true)]])

private def originalPieces (q : Query) : Option Bool :=
  GuardFactor.collect ((Joint.packets q).map (AffineObservationRank.solve 2))

private def ranks (q : Query) : List Nat := (pieces q).map (fun p => (coordinates p).length)

theorem bridge_controls :
    (coordinates (bridge true)).length = 4 ∧
    originalPieces (bridge true) = none ∧
    (tidy (bridge true)).2 = [[(0,true),(1,true)],[(2,true),(3,true)]] ∧
    ranks (bridge true) = [0,2,2] ∧
    AffineObservationRank.Components.solve 2 (bridge true) = some true ∧
    (tidy (bridge false)).2 = [[(0,true),(1,true)],[(2,true),(3,true)],[(0,false),(2,false)]] ∧
    ranks (bridge false) = [0,4] ∧
    AffineObservationRank.Components.solve 2 (bridge false) = none := by
  decide +kernel

private def triple (a b c : Nat) : Clause Nat := [(a,true),(b,true),(c,true)]

private def bad : CNF Nat :=
  [triple 0 1 4,triple 0 3 6,triple 0 2 3,triple 4 5 6,triple 1 3 5,triple 1 2 6]

private def good : CNF Nat :=
  [triple 0 1 4,triple 0 3 6,triple 0 4 3,triple 4 5 6,triple 1 3 5,triple 1 2 6]

private def paired (p : CNF Nat) : CNF Nat := p ++ good.relabel (· + 16)

theorem disjoint_controls :
    ObservationRank.quick 2 (paired good) = none ∧ ObservationRank.quick 2 (paired bad) = none ∧
    quick 2 (paired good) = some true ∧ quick 2 (paired bad) = some false := by
  decide +kernel

private def packed (p : CNF Nat) : CNF Nat := (pad (LinearEncoding.reduce (toEUThreeSAT p))).dedup

theorem raw_routes :
    solveRecovered 2 (packed (paired good)) = some true ∧ solveRecovered 2 (packed (paired bad)) = some false := by
  have yes : recoverPositive (packed (paired good)) = some (paired good) := recover_compiled (by decide +kernel)
  have no : recoverPositive (packed (paired bad)) = some (paired bad) := recover_compiled (by decide +kernel)
  exact ⟨by simp [solveRecovered,compactSolve,yes,disjoint_controls.2.2.1],
    by simp [solveRecovered,compactSolve,no,disjoint_controls.2.2.2]⟩

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ObservationComponents.Replay
