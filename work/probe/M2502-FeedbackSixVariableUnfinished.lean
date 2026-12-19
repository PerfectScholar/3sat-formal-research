import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareFeedbackClosure
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback.Controls

set_option maxHeartbeats 24000000
set_option maxRecDepth 50000

def connected : System :=
  [[(0,1),(1,1),(2,2),(3,-2),(4,2)],[(0,1),(1,-2),(2,-2),(3,2),(4,-1)]]

def residualCase : System :=
  [[(0,1),(2,-2),(3,2),(4,-2),(5,-1)],[(0,-2),(1,1),(2,1),(3,-1),(4,1),(5,-2)]]

theorem connected_base_open : Square.search 0 connected=none := by decide +kernel

theorem connected_first_contracts : (step connected).map (fun vs=>(names vs).length)=some 4 := by decide +kernel

theorem connected_closes : close connected=some [[],[]] := by decide +kernel

theorem connected_live : ∃ a,Satisfies connected a := by
  apply (close_exact connected).mp
  rw [connected_closes]
  exact ⟨fun _=>false,fun v vm=>by simp at vm; subst v; rfl⟩

theorem partial_base_open : Square.search 0 residualCase=none := by decide +kernel

theorem partial_square_open : Square.search 1 residualCase=none := by decide +kernel

theorem partial_first_contracts : (step residualCase).map (fun vs=>(names vs).length)=some 5 := by decide +kernel

theorem odd_rejects : step Kernel.Controls.odd=none := by decide +kernel

theorem five_stationary : step Square.Controls.oddFive=some Square.Controls.oddFive := by decide +kernel

theorem five_closes_unchanged : close Square.Controls.oddFive=some Square.Controls.oddFive :=
  fixed_iterate _ _ five_stationary

#print axioms connected_base_open
#print axioms connected_first_contracts
#print axioms connected_closes
#print axioms connected_live
#print axioms partial_base_open
#print axioms partial_square_open
#print axioms partial_first_contracts
#print axioms odd_rejects
#print axioms five_stationary
#print axioms five_closes_unchanged

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback.Controls

