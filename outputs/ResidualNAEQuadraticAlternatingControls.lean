import ResidualNAEQuadraticAlternating
import ResidualNAEQuadraticBatchControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Alternating.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery (paired)

set_option maxHeartbeats 3100000
set_option maxRecDepth 18000

def triangle (lastOpposite : Bool) : CNF Nat :=
  paired (Batch.Controls.branch true false ++
    [[(5,true),(5,true),(7,true)],[(3,true),(3,true),(7,false)],
     [(3,true),(3,true),(5,lastOpposite)]])

private def source (f : CNF Nat) : Energy := Budget.normalize ((compile f).getD (0,[]))

private def observations (opposite : Bool) :=
  let e := source (triangle opposite)
  let after := Iteration.tick e
  ((e.1-Budget.floor e.2,Budget.pins e), (Iteration.advance e).map Prod.fst,
    (after.1-Budget.floor after.2,Budget.pins after), Iteration.fuel after,
    Budget.solve (triangle opposite),solve (triangle opposite))

#eval (observations true,observations false)

private def afterBatch (opposite : Bool) : Energy := Iteration.tick (source (triangle opposite))

theorem start_has_no_pins :
    Budget.pins (source (triangle true)) = [] ∧ Budget.pins (source (triangle false)) = [] := by
  exact ⟨rfl,rfl⟩

theorem same_batch_exposes_three_pins :
    (Iteration.advance (source (triangle true))).map Prod.fst = some [0,1] ∧
    (Iteration.advance (source (triangle false))).map Prod.fst = some [0,1] ∧
    Budget.pins (afterBatch true) = [((5,7),true),((3,7),false),((3,5),true)] ∧
    Budget.pins (afterBatch false) = [((5,7),true),((3,7),false),((3,5),false)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem batch_reduces_normalized_slack (opposite : Bool) :
    (source (triangle opposite)).1 - Budget.floor (source (triangle opposite)).2 = 12 ∧
    (afterBatch opposite).1 - Budget.floor (afterBatch opposite).2 = 8*4 ∧
    Iteration.fuel (afterBatch opposite) = 5 := by
  cases opposite <;> exact ⟨rfl,rfl,rfl⟩

theorem consistent_feedback_accepts :
    Budget.solve (triangle true) = none ∧ solve (triangle true) = some true := by
  decide +kernel

theorem inconsistent_feedback_rejects :
    Budget.solve (triangle false) = none ∧ solve (triangle false) = some false := by
  decide +kernel

#print axioms start_has_no_pins
#print axioms same_batch_exposes_three_pins
#print axioms batch_reduces_normalized_slack
#print axioms consistent_feedback_accepts
#print axioms inconsistent_feedback_rejects

end CanonicalResidual.NAE.QuadraticStar.Batch.Alternating.Controls
