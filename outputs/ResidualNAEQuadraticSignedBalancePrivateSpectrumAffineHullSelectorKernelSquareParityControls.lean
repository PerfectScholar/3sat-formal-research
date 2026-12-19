import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityClosure
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareFeedbackControls
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Controls

set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

def coupled : System :=
  [[(0,-1),(1,3),(2,-3),(3,-2),(4,-1)],[(0,3),(1,1),(2,1),(3,2),(4,-3)]]

theorem prior_stationary : Feedback.step coupled=some coupled := by decide +kernel

theorem local_open : action (names coupled) (rowRows coupled)=some none := by decide +kernel

theorem higher_four : (pairRows (Kernel.prepare (liftSystem coupled))).any
    (fun e=>decide (e.vars.length=4 ∧ e.vars.Nodup))=true := by decide +kernel

theorem combined_contracts : (step coupled).map (fun vs=>(names vs).length)=some 4 := by decide +kernel

theorem coupled_closes : close coupled=some [[],[]] := by decide +kernel

theorem coupled_live : ∃ a,Satisfies coupled a := by
  apply (close_exact coupled).mp
  rw [coupled_closes]
  exact ⟨fun _=>false,fun v vm=>by simp at vm; subst v; rfl⟩

theorem odd_local_rejects : action (names Square.Controls.oddFive) (rowRows Square.Controls.oddFive)=none := by decide +kernel

theorem odd_closes : close Square.Controls.oddFive=none := by decide +kernel

theorem fixed_flag : (fastTick^[2] (false,some Square.Controls.oddFive)).1=true := by decide +kernel

#print axioms prior_stationary
#print axioms local_open
#print axioms higher_four
#print axioms combined_contracts
#print axioms coupled_closes
#print axioms coupled_live
#print axioms odd_local_rejects
#print axioms odd_closes
#print axioms fixed_flag

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Controls

