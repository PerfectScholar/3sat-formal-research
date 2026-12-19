import ResidualMonotoneSelectorBoundaryNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary

open Cslib.Logic.PL

set_option maxRecDepth 9000
set_option maxHeartbeats 2000000

private def examplePlan : Plan :=
  ([],([((0,1),[(10,true)]),((2,3),[(20,false)])],[[(0,1)]]))

private def coupled : Closed :=
  ([⟨[10,11],false⟩,⟨[11,12],false⟩,⟨[20,21],false⟩],
    [[(12,false)],[(20,true)]])

private def separated : Closed :=
  ([⟨[10,11],false⟩,⟨[31,12],false⟩,⟨[20,21],false⟩],
    [[(12,false)],[(20,true)]])

theorem unused_posting_does_not_seed :
    deltaSeeds examplePlan = [10] ∧ 20 ∉ reachable coupled (deltaSeeds examplePlan) := by
  decide +kernel

theorem transitive_boundary_keeps_the_terminal_clause :
    reachable coupled (deltaSeeds examplePlan) = [10,11,12] ∧
      (splitCore examplePlan coupled).1.2 = [[(12,false)]] ∧
      (splitCore examplePlan coupled).2.1 = [⟨[20,21],false⟩] := by
  decide +kernel

theorem severing_the_link_detaches_the_clause :
    reachable separated (deltaSeeds examplePlan) = [10,11] ∧
      (splitCore examplePlan separated).1.2 = [] ∧
      (splitCore examplePlan separated).2.2 = [[(12,false)],[(20,true)]] := by
  decide +kernel

private def mixed : Closed :=
  ([⟨[10,11],false⟩,⟨[12,13],false⟩,⟨[20,21],false⟩],
    [[(11,false),(12,true)],[(13,false)],[(20,true)]])

theorem boundary_crosses_clause_and_affine_supports :
    reachable mixed (deltaSeeds examplePlan) = [10,11,12,13] ∧
      (splitCore examplePlan mixed).1.2 = [[(11,false),(12,true)],[(13,false)]] ∧
      (splitCore examplePlan mixed).2.2 = [[(20,true)]] := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary
