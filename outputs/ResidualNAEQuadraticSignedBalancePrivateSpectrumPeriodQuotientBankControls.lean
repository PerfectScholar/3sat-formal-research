import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodQuotientBankNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls
import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodLearnControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientBank.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open TallyBank (ValidState)
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def r1 : TallyRow := ([(0,1),(1,1),(2,1)],[-1,1])
def r2 : TallyRow := ([(0,1),(2,1),(3,1)],[-1,1])
def r3 : TallyRow := ([(0,1),(3,1),(1,1)],[-1,1])
def anchor : TallyState := ([],[r1,r2,r3])
def single : TallyState := ([⟨[0,0,1,1,2,2],false⟩],[r1])

theorem anchor_closure_fixed : CombinedJoint.step 3 anchor=anchor := by decide +kernel

theorem prior_anchor_none : TagBasis.solve 3 anchor=none := by decide +kernel

theorem anchor_complete : ready (reports 2 3 anchor)=true := by decide +kernel

theorem anchor_positive : solve 2 3 anchor=some true := by
  unfold solve
  rw [prior_anchor_none]
  decide +kernel

theorem prior_single_none : TagBasis.solve 3 single=none := by decide +kernel

theorem single_positive : solve 2 3 single=some true := by
  unfold solve
  rw [prior_single_none]
  decide +kernel

def fanoQ : CanonicalResidual.PhaseJoin.AffineCoverLeaf.Query :=
  ([],[[Learn.equation [2,3],Learn.equation [1,3]],
       [Learn.equation [4,5],Learn.equation [1,5]],
       [Learn.equation [6,7],Learn.equation [1,7]],
       [Learn.equation [4,6],Learn.equation [2,6]],
       [Learn.equation [5,7],Learn.equation [2,7]],
       [Learn.equation [4,7],Learn.equation [3,7]],
       [Learn.equation [5,6],Learn.equation [3,6]]])

theorem fano_complete : ready (reports 2 3 Combined.Controls.fanoState)=true ∧
    query [] (reports 2 3 Combined.Controls.fanoState)=fanoQ := by decide +kernel

theorem fano_query_reconstructs : CanonicalResidual.PhaseJoin.AffineCoverLeaf.SAT fanoQ↔∃ a,Direction.Models Combined.Controls.fanoState a := by
  have valid : ValidState 3 Combined.Controls.fanoState := (TallyBank.Closure.validFlag_exact 3 _).mp (by decide +kernel)
  rw [← fano_complete.2]
  exact query_exact 2 3 _ valid fano_complete.1

#print axioms anchor_closure_fixed
#print axioms prior_anchor_none
#print axioms anchor_complete
#print axioms anchor_positive
#print axioms prior_single_none
#print axioms single_positive
#print axioms fano_complete
#print axioms fano_query_reconstructs

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientBank.Controls


