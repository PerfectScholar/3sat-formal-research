import ResidualNAEQuadraticSignedBalanceClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Controls

open Constraint (HoldsBalances)
set_option maxHeartbeats 25000000
set_option maxRecDepth 40000

def left : Vertices := [(1,true),(2,true),(3,true),(4,true)]
def right : Vertices := [(1,true),(2,true),(3,true),(5,true)]
def rows : Constraint.Balances := [left,right]

def edges : List Pin := cliquePins left++cliquePins right
def bank : Capacities := edges.dedup.map (fun p=>(p,edges.count p))

theorem trace_overlap :
    (Constraint.prepare bank).1=[] ∧ (Constraint.prepare bank).2.1=[] ∧
    (Constraint.prepare bank).2.2.map List.length=[4,4] ∧
    (reduce (Constraint.prepare bank).2.2).map List.length=[2,4] := by decide +kernel

theorem shared_exchange : (reduce rows).map List.length=[2,4] ∧
    reduce [left,left]=[left.reverse] := by decide +kernel

theorem shared_equality (a : Nat→Bool) (h : HoldsBalances a rows) : a 4=a 5 := by
  have leftZero := even_zero a left (by decide) (h _ (by simp [rows]))
  have rightZero := even_zero a right (by decide) (h _ (by simp [rows]))
  have l : left=[(1,true),(2,true),(3,true)]++[(4,true)] := rfl
  have r : right=[(1,true),(2,true),(3,true)]++[(5,true)] := rfl
  rw [l,tally_append,tally_cons] at leftZero
  rw [r,tally_append,tally_cons] at rightZero
  cases h4 : a 4 <;> cases h5 : a 5 <;>
    simp [sign,Cslib.Logic.PL.Literal.eval,h4,h5,tally] at leftZero rightZero ⊢ <;> omega

#print axioms trace_overlap
#print axioms shared_exchange
#print axioms shared_equality

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Controls

