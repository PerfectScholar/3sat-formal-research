import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWeightedChainNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

def chainFourLiterals : Cslib.Logic.PL.Clause Nat := [(0,true),(1,true),(2,true),(3,true)]

theorem chain_four_print :
    cliqueChainRows [4] chainFourLiterals=[[(0,true),(1,true),(4,true)],[(4,false),(2,true),(3,true)]] :=
  by decide +kernel

theorem chain_four_bad_choice :
    cliqueChainBad [4] chainFourLiterals (fun _=>false)=1 ∧
    cliqueChainBad [4] chainFourLiterals (fun v=>v==4)=1 := by decide +kernel

theorem chain_four_mixed_choice :
    cliqueChainBad [4] chainFourLiterals (fun v=>v==0)=0 := by decide +kernel

theorem chain_four_weighted_cost :
    energyCost (fun _=>false) (cliqueChainEnergyRows 2 [4] chainFourLiterals)=4 ∧
    energyCost (fun v=>v==0) (cliqueChainEnergyRows 2 [4] chainFourLiterals)= -4 := by
  constructor
  · rw [clique_chain_energy_cost 2 [4] chainFourLiterals (by rfl),chain_four_bad_choice.1]
    norm_num
  · rw [clique_chain_energy_cost 2 [4] chainFourLiterals (by rfl),chain_four_mixed_choice]
    norm_num

#print axioms chain_four_print
#print axioms chain_four_bad_choice
#print axioms chain_four_mixed_choice
#print axioms chain_four_weighted_cost

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

