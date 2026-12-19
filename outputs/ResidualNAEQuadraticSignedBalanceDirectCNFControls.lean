import ResidualNAEQuadraticSignedBalanceDirectCNF

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Cubes.Direct.Controls

open Cslib.Logic.PL
set_option maxHeartbeats 45000000
set_option maxRecDepth 50000

def one : CNF Nat := [[(1,true),(2,false),(3,true)]]

def emptyClause : CNF Nat := [[]]

def allForbidden : CNF Nat :=
  FourPortTable.patterns.map fun p=>[(1,!p.1),(2,!p.2.1),(3,!p.2.2)]

theorem one_shape : reduceCNF one=[[(4,true),(1,true),(2,false),(3,true),(5,true)]] := by decide +kernel

theorem one_decision : decideCNF 3 one=some true := by decide +kernel

theorem empty_decision : decideCNF 3 emptyClause=some false := by decide +kernel

theorem all_forbidden_decision : decideCNF 3 allForbidden=some false := by decide +kernel

#print axioms one_shape
#print axioms one_decision
#print axioms empty_decision
#print axioms all_forbidden_decision

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Cubes.Direct.Controls
