import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagCoverNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagDenialControls
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagCover.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def r : TallyRow := ([(0,1),(1,2)],[-1,1,3])
def q : TallyRow := ([(0,2),(1,1)],[-1,1,3])
def t : TallyRow := ([(0,3),(1,2)],[-1,1,5])
def u : TallyRow := ([(0,1),(1,3)],[-2,2,4])
def exampleState : TallyState := ([],[r,q,t])
def wide : TallyState := ([],[r,q,u])

theorem prior_closure_fixed : CombinedJoint.step 5 exampleState=exampleState := by decide +kernel

theorem cover_uses_two_of_three_pairs : (cells 5 exampleState).map Prod.snd=[true,false,true] ∧
    covers exampleState.2 (cells 5 exampleState)=true := by decide +kernel

theorem prior_none : TagDenial.solve 5 exampleState=none := by decide +kernel

theorem covered_positive : solve 5 exampleState=some true := by decide +kernel

theorem covered_but_wide : (cells 5 wide).map Prod.snd=[true,true,true] ∧
    covers wide.2 (cells 5 wide)=true ∧
    AffineBinaryAbsorption.solveBinary (query (plan 5 wide))=none ∧ solve 5 wide=none := by decide +kernel

theorem wide_satisfiable : ∃ a,Direction.Models wide a := by
  refine ⟨fun _=>true,by simp [wide,AffineSystem.Holds],?_⟩
  intro row used
  simp only [wide,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl|rfl|rfl <;> unfold Direction.Holds <;> decide +kernel

theorem fano_lacks_exact_cover : covers Combined.Controls.fanoState.2 (cells 3 Combined.Controls.fanoState)=false := by decide +kernel

#print axioms prior_closure_fixed
#print axioms cover_uses_two_of_three_pairs
#print axioms prior_none
#print axioms covered_positive
#print axioms covered_but_wide
#print axioms wide_satisfiable
#print axioms fano_lacks_exact_cover

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagCover.Controls

