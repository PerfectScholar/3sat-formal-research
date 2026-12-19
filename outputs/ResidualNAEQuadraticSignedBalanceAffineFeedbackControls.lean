import ResidualNAEQuadraticSignedBalanceAffineFeedback
import ResidualNAEQuadraticSignedBalanceParityClosureControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.AffineFeedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)
set_option maxHeartbeats 25000000
set_option maxRecDepth 40000

def r1 : Vertices := [(1,true),(2,false),(3,false),(4,false)]
def r2 : Vertices := [(1,true),(2,false),(5,false),(6,false)]
def r3 : Vertices := [(3,true),(4,false),(5,false),(7,false)]

def edges : List Pin := cliquePins r1++cliquePins r2++cliquePins r3

def bank : Capacities := (edges.dedup.map (fun p=>(p,edges.count p)))++
  [(((6,8),true),1),(((7,8),true),1)]

def config := Constraint.prepare bank
def state : Feedback.State := (config.1,config.2.2)

theorem raw_three_cliques :
    (SignedClique.assess bank).1=6 ∧ config.2.1=[] ∧ config.2.2.map List.length=[4,4,4] ∧
    XORSAT.solve (equations config.1)=true := by decide +kernel

theorem earlier_feedback_pending :
    Feedback.Controls.reject state=false ∧ (reduce config.2.2).map List.length=[4,4,4] := by decide +kernel

theorem affine_rejection : AffineProjection.propagate state=none ∧ close state=none := by decide +kernel

def satState : Feedback.State := ([((6,8),true),((7,8),false)],[r1,r2,r3])
def satAssignment (v : Nat) : Bool := [4,6].contains v

theorem sat_control : Feedback.Models satState satAssignment := by
  constructor
  · apply (CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.pins_hold _ _).mpr
    intro p pm
    simp [satState] at pm
    rcases pm with rfl | rfl <;> decide
  · intro r rm
    simp [satState] at rm
    rcases rm with rfl | rfl | rfl <;> decide

theorem sat_preserved : Feedback.OptionModels (close satState) satAssignment :=
  (close_exact satState satAssignment).mpr sat_control

#print axioms raw_three_cliques
#print axioms earlier_feedback_pending
#print axioms affine_rejection
#print axioms sat_control
#print axioms sat_preserved

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.AffineFeedback.Controls


