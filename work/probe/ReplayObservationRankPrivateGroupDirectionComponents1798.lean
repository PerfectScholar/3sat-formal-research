import ResidualAffineObservationRankPrivateGroupDirectionComponentsSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Components.Replay

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Query)
open Phases (Input)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 12500000
set_option maxRecDepth 24500

private def h (i : Nat) : Nat := 2*i+2
private def z (i : Nat) : Nat := 2*i+3
private def rows (n : Nat) : Equations :=
  (List.range n).map fun i => ⟨[h i,z i,0],false⟩
private def pair (i : Nat) : CNF Nat :=
  [[(h i,true),(0,true)],[(z i,true),(0,false)]]
private def clauses (n : Nat) : CNF Nat := (List.range n).flatMap pair
private def input (n : Nat) : Input := ((rows n,[0]),clauses n)
private def hardPair : Input := ((⟨[h 0,h 1],true⟩ :: rows 6,[0]),clauses 6)
private def query : Query := (rows 6,clauses 6 ++ [[(0,true)]])

theorem shared_visible_column_and_six_private_components :
    (Joint.groups (rows 6,clauses 6)).length = 1 ∧
    (basis (input 6)).length = 6 ∧
    (groups (tagged (input 6))).length = 6 ∧
    (parts (input 6)).map List.length = [0,2,2,2,2,2,2] := by
  decide +kernel

theorem merged_pair_detected :
    (basis hardPair).length = 5 ∧ (groups (tagged hardPair)).length = 5 ∧
    ((parts hardPair).map List.length).count 4 = 1 := by
  decide +kernel

theorem both_verdicts :
    PrivateRank.decideBlock 1 (input 6) = none ∧ PrivateRank.decideBlock 1 hardPair = none ∧
    decideBlock 1 (input 6) = some false ∧ decideBlock 1 hardPair = some true := by
  decide +kernel

theorem actual_offer : offer 1 query (clauses 6) = some (rows 6,[[(0,true)]]) := by
  have outside : (PrivateGroupMass.remainder query.2 (clauses 6)).distinctVars = [0] := by
    decide +kernel
  have drop : (PrivateGroupMass.dropGroup query (clauses 6) == (rows 6,[[(0,true)]])) = true := by
    decide +kernel
  have good : eligible 1 query (clauses 6) = true := by
    unfold eligible
    rw [outside]
    exact beq_iff_eq.mpr both_verdicts.2.2.1
  simp [offer,good,beq_iff_eq.mp drop]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Components.Replay

