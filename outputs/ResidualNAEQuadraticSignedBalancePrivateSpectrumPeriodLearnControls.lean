import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodLearnClosureNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn.Controls

open Cslib.Logic.PL Cslib.Complexity
open Period.Controls (hiddenPeriod broken nae)
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

theorem hidden_basis : close 15 hiddenPeriod=[equation [3],equation [1,2],equation [0,2]] := by decide +kernel

theorem broken_basis : close 15 broken=[equation [3],equation [2],equation [1],equation [0]] := by decide +kernel

theorem nae_basis : close 3 nae=[equation [1,2],equation [0,2]] := by decide +kernel

theorem hidden_period_space (m : Mask) :
    Stable hiddenPeriod m↔m.contains 3=false ∧ m.contains 1=m.contains 2 ∧ m.contains 0=m.contains 2 := by
  have valid : TallyProject.Valid 15 hiddenPeriod := by refine ⟨?_,?_⟩ <;> decide +kernel
  rw [←close_exact 15 hiddenPeriod valid m,hidden_basis]
  have unpack : AffineSystem.Holds [equation [3],equation [1,2],equation [0,2]] m.contains↔
      (equation [3]).Holds m.contains ∧ (equation [1,2]).Holds m.contains ∧ (equation [0,2]).Holds m.contains := by
    simp [AffineSystem.Holds]
  rw [unpack,parity_equation,parity_equation,parity_equation]
  simp only [Frequency.parity,Bool.xor_false]
  cases m.contains 3 <;> cases m.contains 1 <;> cases m.contains 0 <;> cases m.contains 2 <;> decide

theorem fano_rows_two_observations : Combined.Controls.fanoState.2.all
    (fun r=>(close 3 r).length==2)=true := by decide +kernel

#print axioms hidden_basis
#print axioms broken_basis
#print axioms nae_basis
#print axioms hidden_period_space
#print axioms fano_rows_two_observations

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn.Controls

