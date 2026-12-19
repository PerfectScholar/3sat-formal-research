import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityEchelonFeedback

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon.Controls

open Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

def hidden : System :=
  [[(0,0),(1,-1),(2,0),(3,1),(4,0)],[(0,4),(1,3),(2,4),(3,5),(4,4)]]

def scaledOdd : System := [[(0,4),(1,4),(2,4),(3,4),(4,4)]]

theorem hidden_primitive : hidden.map PrimitiveModFour.scale=[1,1] := by decide +kernel

theorem old_fixed : Saturation.step hidden (Saturation.initial hidden)=some (Saturation.initial hidden) := by decide +kernel

theorem old_close : Saturation.close hidden=some (Saturation.initial hidden) :=
  Saturation.fixed_iterate hidden _ _ old_fixed

theorem hidden_new_equations : (newRows hidden).any (fun e=>e.vars.isEmpty && e.rhs)=true := by decide +kernel

theorem hidden_rejects : close hidden=none := by decide +kernel

theorem hidden_dead : ¬∃ a,Satisfies hidden a := by
  have h := close_valid hidden
  rw [hidden_rejects] at h
  exact h

theorem scaled_old_consistent : XORSAT.solve (Saturation.initial scaledOdd)=true := by decide +kernel

theorem scaled_rejects : close scaledOdd=none := by decide +kernel

#print axioms hidden_primitive
#print axioms old_fixed
#print axioms old_close
#print axioms hidden_new_equations
#print axioms hidden_rejects
#print axioms hidden_dead
#print axioms scaled_old_consistent
#print axioms scaled_rejects

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon.Controls


