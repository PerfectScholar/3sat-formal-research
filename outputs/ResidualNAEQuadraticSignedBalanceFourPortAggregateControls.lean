import ResidualNAEQuadraticSignedBalanceFourPortAggregateNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Aggregate.Controls

open Constraint (Balances)
set_option maxHeartbeats 25000000
set_option maxRecDepth 40000

def boundary : Ports := (0,1,2,3)

def repeated : Balances := FourPortTable.bank 0
  [(false,false,false),(false,false,false),(false,false,false)]

def incompatible : Balances := FourPortTable.bank 0 FourPortTable.patterns

theorem repeated_distinct_rows : repeated.dedup.length=3 := by decide +kernel

theorem repeated_split : (BoundaryDiscover.split (ports boundary) repeated).length=3 := by decide +kernel

theorem repeated_merged : (rewriteAt 3 boundary repeated).map List.length=some 1 := by decide +kernel

theorem repeated_decision :
    (rewriteAt 3 boundary repeated).bind (fun rs=>BoundaryProjection.Closure.decidePending 3 (some rs))=some true := by decide +kernel

theorem incompatible_decision : rewriteAt 3 boundary incompatible=none := by decide +kernel

theorem unresolved_kept (q : Balances) (rep : List Report) :
    q∈kept ((q,none)::rep) := by simp [kept]

#print axioms repeated_distinct_rows
#print axioms repeated_split
#print axioms repeated_merged
#print axioms repeated_decision
#print axioms incompatible_decision
#print axioms unresolved_kept

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Aggregate.Controls
