import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundlePairControls
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyAffineControls
import ResidualHornPairAllDepthFixtures

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Combined.Controls

open Direction (TallyRow TallyState)
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

theorem shared_block_sat : TallyAffine.decideAffine (run 4 Bundle.Pair.Controls.input)=some true := by decide +kernel

theorem shared_block_unsat : TallyAffine.decideAffine (run 4 ([],Bundle.Controls.conflict))=some false := by decide +kernel

theorem odd_cycle_decided : TallyAffine.decideAffine (run 4 TallyBank.Controls.cycle)=some false := by decide +kernel

theorem original_joint_bank : solveBank ([],[[(0,true),(1,true),(2,true),(3,true)],[(0,true),(1,true),(2,false),(3,false)]])=some true := by decide +kernel

def triad (xs : List Nat) : TallyRow := (xs.map fun x=>(x,(1:Int)),[-1,1])
def fanoState : TallyState := ([],CanonicalResidual.NAE.fanoTriples.map triad)
def tetraState : TallyState := ([],[[0,1,2],[0,1,3],[0,2,3],[1,2,3]].map triad)

theorem fano_fixed_step : step 3 fanoState=fanoState := by decide +kernel

theorem tetra_fixed_step : step 3 tetraState=tetraState := by decide +kernel

theorem tetra_witness : Direction.Models tetraState (fun x=>decide (x<2)) := by
  refine ⟨?_,?_⟩
  · intro e em
    cases em
  · intro r rm
    change r∈[triad [0,1,2],triad [0,1,3],triad [0,2,3],triad [1,2,3]] at rm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rm
    rcases rm with rfl|rfl|rfl|rfl <;> unfold Direction.Holds <;> decide +kernel

theorem both_undecided :
    TallyAffine.decideAffine (close 3 fanoState)=none ∧ TallyAffine.decideAffine (close 3 tetraState)=none := by
  unfold close
  rw [Function.iterate_fixed fano_fixed_step,Function.iterate_fixed tetra_fixed_step]
  decide +kernel

#print axioms shared_block_sat
#print axioms shared_block_unsat
#print axioms odd_cycle_decided
#print axioms original_joint_bank
#print axioms fano_fixed_step
#print axioms tetra_fixed_step
#print axioms tetra_witness
#print axioms both_undecided

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Combined.Controls
