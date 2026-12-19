import ResidualPrivateXORProjectionNative
import ResidualPrivateXORProjectionLower
import ResidualAffinePropagationBarrier

namespace CanonicalResidual.PhaseJoin.PrivateXORProjection.Fixture

open Cslib.Logic.PL Cslib.Complexity
open AffineDenialFusion (Query)

private def left : Clause Nat := [(0,true),(1,true),(2,false)]
private def right : Clause Nat := [(0,false),(2,true),(3,true)]
private def source : CNF Nat := [left,right]

theorem eliminates_private_selector :
    tryBounded (AffinePropagationBarrier.encode source) = some
      ([AffinePropagationBarrier.row 1],AffinePropagationBarrier.links (right,1) ++ [left.map AffinePropagationBarrier.lifted]) := by
  decide +kernel

private def loadRows (v count tag : Nat) : CNF Nat := (List.range count).map fun i => [(v,false),(3*i+3+tag,true)]

private def independentLoads (n : Nat) : Query :=
  ([row (0,1,2)],loadRows 0 n 0 ++ loadRows 1 n 1 ++ loadRows 2 n 2)

theorem bounded_budget_rejects_growth : check (independentLoads 2) = true ∧
    (independentLoads 2).2.length = 6 ∧ outputCount (independentLoads 2) = 8 ∧
    tryBounded (independentLoads 2) = none := by decide +kernel

theorem three_factored_lists : factored (independentLoads 2) =
    ([],[],([(3,true),(6,true)],[(4,true),(7,true)],[(5,true),(8,true)])) := rfl

theorem no_load_allows_empty_output : tryBounded ([row (0,1,2)],loadRows 1 3 1) = some ([],[]) := by decide +kernel

end CanonicalResidual.PhaseJoin.PrivateXORProjection.Fixture

#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.Fixture.eliminates_private_selector
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.Fixture.bounded_budget_rejects_growth
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.Fixture.three_factored_lists
