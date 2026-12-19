import ResidualNAEQuadraticBudgetClosure
import ResidualNAEQuadraticBatchControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Budget.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery (paired)

set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

def split (opposite : Bool) : CNF Nat :=
  paired (Batch.Controls.branch true true ++ List.replicate 3 [(5,true),(5,true),(6,opposite)])

private def energy (f : CNF Nat) : Energy := (compile f).getD (0,[])

private def path (e : Energy) :=
  let first := normalize e
  ((first.1 - floor first.2,pins first),
    (step first).map (fun r => (r.1 - floor r.2,pins r)),close e)

private def selected (opposite : Bool) : Option Centres :=
  (close (energy (split opposite))).bind (fun e => (Iteration.advance e).map Prod.fst)

private def quartics (opposite : Bool) : Terms :=
  let residual := (close (energy (split opposite))).getD (0,[])
  Batch.Controls.fourTerms (aggregate (polynomial ([0,1],residual.2)))

private def linkedPins : Energy := (-5,[((0,1),-3),((0,2),2),((1,2),-2),((2,3),-2)])

private def parityCycle : CNF Nat :=
  paired [[(0,true),(0,true),(1,false)],[(1,true),(1,true),(2,false)],
    [(2,true),(2,true),(0,true)]]

#eval path linkedPins

#eval ((selected false,solve (split false)), (selected true,solve (split true)))
#eval ((path (energy (split false))).1,(path (energy (split true))).1)
#eval (quartics false,quartics true)
#eval (pins (normalize (energy parityCycle)), solve parityCycle)

theorem opposite_weights_force_second_round :
    path linkedPins = ((4,[((0,1),false)]),some (0,[((2,3),false)]),some (0,[])) := by
  rfl

theorem equal_supports_then_cancel :
    quartics false = [] ∧ selected false = some [0,1] ∧ solve (split false) = some true := by
  refine ⟨rfl,?_⟩
  decide +kernel

theorem opposite_signs_do_not_cancel :
    quartics true = [([2,3,4,5],16)] ∧ selected true = none ∧ solve (split true) = none := by
  refine ⟨rfl,?_⟩
  decide +kernel

theorem inconsistent_cycle_rejects :
    close (energy parityCycle) = none ∧ solve parityCycle = some false := by
  decide +kernel

#print axioms opposite_weights_force_second_round
#print axioms equal_supports_then_cancel
#print axioms opposite_signs_do_not_cancel
#print axioms inconsistent_cycle_rejects

end CanonicalResidual.NAE.QuadraticStar.Batch.Budget.Controls
