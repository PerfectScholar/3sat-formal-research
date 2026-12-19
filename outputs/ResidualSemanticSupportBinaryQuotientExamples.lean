import ResidualSemanticSupportBinaryQuotientNative

namespace CanonicalResidual.SemanticSupport.BinaryQuotient

open Cslib.Logic.PL

private def forward : CNF Nat := [[(0,false),(1,true)],[(1,false),(2,true)]]
private def load : CNF Nat := [[(0,true),(1,false),(2,true)]]

private def cycle : CNF Nat := forward ++ [[(2,false),(0,true)]] ++ load
private def chain : CNF Nat := forward ++ load

theorem cycle_contracts_before_flood :
    SignedFlood.edges 1 cycle = [] ∧ (SignedLearning.advance 1 cycle).numVars = 3 ∧
    (edges cycle).length = 2 ∧ advance 1 cycle = [] := by decide +kernel

theorem chain_does_not_identify : edges chain = [] ∧ (prepare chain).numVars = 3 := by decide +kernel

private def feedsQuotient : CNF Nat :=
  [[(0,false),(1,false)],[(0,true),(2,false)],[(0,false),(1,true),(2,true)]]

private def learned : CNF Nat := SignedLearning.advance 1 feedsQuotient

theorem learned_implication_completes_equation :
    edges feedsQuotient = [] ∧ advance 1 feedsQuotient = learned ∧
    learned.numVars = 3 ∧ feedsQuotient.length < learned.length ∧ SignedFlood.edges 1 learned = [] ∧
    0 ∈ learned.vars ∧ 2 ∈ learned.vars ∧
    HornPair.representative learned (edges learned) 0 = HornPair.representative learned (edges learned) 2 ∧
    (advance 1 learned).numVars = 2 := by decide +kernel

end CanonicalResidual.SemanticSupport.BinaryQuotient
