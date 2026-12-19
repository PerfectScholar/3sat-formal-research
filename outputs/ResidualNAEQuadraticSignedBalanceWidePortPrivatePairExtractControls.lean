import ResidualNAEQuadraticSignedBalanceWidePortPrivatePairExtractNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract.Controls

open Constraint (Balances)
set_option maxHeartbeats 10000000
set_option maxRecDepth 25000

def permuted : Vertices :=
  [(40,false),(1,true),(7,true),(2,false),(99,false),(3,true),(40,false),(4,true),(7,true),(99,false)]

def other : Vertices := [(1,true),(5,true),(6,false)]
def shares : Vertices := [(40,true),(7,false),(6,true)]

def mixed : State := ([],[permuted,other])
def blocked : State := ([],[permuted,shares])
def equationBlocked : State := ([⟨[40,7],false⟩],[permuted,other])

theorem private_count : (privateNames mixed permuted).length=3 := by decide +kernel

theorem mixed_reduced : (reduce mixed).1.length=1 ∧ (reduce mixed).2=[other] := by decide +kernel

theorem shared_not_extracted : inspect blocked permuted=none := by decide +kernel

theorem equation_not_extracted : inspect equationBlocked permuted=none := by decide +kernel

/-- Equal rows can be represented by the same reconstructed assignment. -/
theorem duplicate_reduced :
    (reduce ([],[permuted,permuted,other])).2=[other] := by decide +kernel

#print axioms private_count
#print axioms mixed_reduced
#print axioms shared_not_extracted
#print axioms equation_not_extracted
#print axioms duplicate_reduced

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract.Controls
