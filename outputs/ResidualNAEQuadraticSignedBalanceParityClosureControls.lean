import ResidualNAEQuadraticSignedBalanceParityClosure
import ResidualNAEQuadraticSignedBalanceClosureControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)
set_option maxHeartbeats 25000000
set_option maxRecDepth 40000

def bank : Capacities := BalanceExchange.Controls.bank++[(((4,6),true),1),(((5,6),false),1)]
def cfg := Constraint.prepare bank

def reject (s : State) : Bool :=
  match close s with
  | none => true
  | some q => !(XORSAT.solve (equations q.1))

theorem shared_conflict :
    (SignedClique.assess bank).1=4 ∧ cfg.2.1=[] ∧ cfg.2.2.map List.length=[4,4] ∧
    XORSAT.solve (equations cfg.1)=true ∧ reject (cfg.1,cfg.2.2)=true := by decide +kernel

theorem dominated_row (a : Nat→Bool) :
    ¬|tally a [(1,true),(1,true),(1,true),(2,true)]|≤1 := by
  have q := Dominance.heavy_exact a [(1,true),(1,true),(1,true),(2,true)] (1,true) (by decide)
  intro h
  have size := (q.mp h).1
  exact (by decide : ¬ ([(1,true),(1,true),(1,true),(2,true)] : Vertices).length≤
    2*(Dominance.rest [(1,true),(1,true),(1,true),(2,true)] (1,true)).length+1) size

#print axioms shared_conflict
#print axioms dominated_row

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Feedback.Controls

