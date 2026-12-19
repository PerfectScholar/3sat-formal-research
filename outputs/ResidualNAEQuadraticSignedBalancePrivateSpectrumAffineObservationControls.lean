import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineObservationNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineObservation.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def restricted : TallyRow := ([(0,1),(1,2),(2,4)],[-7,-5])

theorem pinned : possible 7 restricted [1] true=false ∧
    possible 7 restricted [2] true=false := by decide +kernel

theorem free : possible 7 restricted [0] true=true ∧
    possible 7 restricted [0] false=true := by decide +kernel

theorem parity_cross : possible 7 restricted [0,1] true=true ∧
    possible 7 restricted [0,1] false=true := by decide +kernel

theorem pinned_semantic (a : Nat→Bool) (good : Direction.Holds a restricted) :
    ¬ (AffineEquation.mk [1] true).Holds a := by
  intro h
  have bound : TallyProject.mass restricted.1≤7 := by decide +kernel
  have yes := (possible_exact 7 restricted [1] true bound).mpr ⟨a,good,h⟩
  rw [pinned.1] at yes
  contradiction

#print axioms pinned
#print axioms free
#print axioms parity_cross
#print axioms pinned_semantic

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineObservation.Controls
