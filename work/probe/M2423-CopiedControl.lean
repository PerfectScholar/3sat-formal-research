import ResidualNAEQuadraticSignedBalanceModFourControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFour.Controls

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def copiedRows : Balances := complements.zipIdx.map (fun p=>
  p.1.zipIdx.map (fun q=>(10+4*p.2+q.2,q.1.2)))

def links : List Pin := complements.zipIdx.flatMap (fun p=>
  p.1.zipIdx.map (fun q=>((q.1.1,10+4*p.2+q.2),false)))

def copiedBank : Capacities :=
  ((copiedRows.flatMap cliquePins).map (·,1))++links.map (·,1)

def copiedConfig := Constraint.prepare copiedBank
def copiedState : Feedback.State := (copiedConfig.1,copiedConfig.2.2)

theorem copied_trace :
    (SignedClique.assess copiedBank).1=14 ∧ copiedConfig.1.length=28 ∧ copiedConfig.2.1=[] ∧
      copiedConfig.2.2.map List.length=List.replicate 7 4 := by decide +kernel

theorem copied_modular_rejection : ModFour.consistent copiedState=false := by decide +kernel


#print axioms copied_trace
#print axioms copied_modular_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFour.Controls
