import ResidualAffineObservationRankPrivateGroupJointWidth

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.WidthReplay

open Cslib.Logic.PL
open Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (deny)
open AffineRelativeBasis (select)

set_option maxHeartbeats 6200000
set_option maxRecDepth 18500

-- The denial pins x₀,x₁,x₂ and y₀,y₁,y₂ can each be chosen in every
-- exterior fibre. They coincide only at the zero exterior reading.
private def outside : List Nat := [0,1,2]
private def board : Equations := [⟨[0,3,6],false⟩,⟨[1,4,7],false⟩,⟨[2,5,8],false⟩]
private def left : Clause Nat := [(3,true),(4,true),(5,true)]
private def right : Clause Nat := [(6,true),(7,true),(8,true)]
private def problem : Problem := obstruction board outside [left,right]

theorem sharp_width_three :
    (deny (left ++ right)).length = 6 ∧
    privateDenialRank board outside left = 3 ∧
    privateDenialRank board outside right = 3 ∧
    ((Readings.compile problem).2.map List.length) = [3] := by
  decide +kernel

-- Relative rank zero ceases to be a bound when the base admits exterior
-- assignments where an individual denial is already impossible.
private def exteriorPins : List Nat := [0,1]
private def firstPin : Clause Nat := [(0,true)]
private def secondPin : Clause Nat := [(1,true)]

theorem unrestricted_base_fails :
    privateDenialRank [] exteriorPins firstPin = 0 ∧ privateDenialRank [] exteriorPins secondPin = 0 ∧
    (select [] (image (deny (firstPin ++ secondPin)) exteriorPins)).length = 2 := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.WidthReplay

