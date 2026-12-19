import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareClosure
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Controls

set_option maxHeartbeats 18000000
set_option maxRecDepth 40000

def positive : System := [[(0,1),(1,1),(2,2)]]
def oddFive : System := [[(0,1),(1,1),(2,1),(3,1),(4,1)]]

theorem odd_initial_open : search 0 Kernel.Controls.odd=none := by decide +kernel

theorem odd_lift_rejects : search 1 Kernel.Controls.odd=some false := by decide +kernel

theorem positive_initial_open : search 0 positive=none := by decide +kernel

theorem positive_lift_accepts : search 1 positive=some true := by decide +kernel

theorem positive_live : ∃ a,Satisfies positive a := (search_exact 1 _ true positive_lift_accepts).mp rfl

theorem odd_lift_shape : (names (liftSystem Kernel.Controls.odd)).length=4 ∧
    ((liftSystem Kernel.Controls.odd).map List.length).sum=9 := by decide +kernel

theorem odd_five_open : search 1 oddFive=none := by decide +kernel

theorem odd_five_dead : ¬∃ a,Satisfies oddFive a := by
  rintro ⟨a,fit⟩
  have eq := fit [(0,1),(1,1),(2,1),(3,1),(4,1)] List.mem_cons_self
  simp [Gram.read,Gram.entryValue] at eq
  have parity (i : Nat) : Gram.spinVal (a i)%2=1 := by
    cases a i <;> simp [Gram.spinVal]
  have a0 := parity 0
  have a1 := parity 1
  have a2 := parity 2
  have a3 := parity 3
  have a4 := parity 4
  omega

#print axioms odd_initial_open
#print axioms odd_lift_rejects
#print axioms positive_initial_open
#print axioms positive_lift_accepts
#print axioms positive_live
#print axioms odd_lift_shape
#print axioms odd_five_open
#print axioms odd_five_dead

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Controls

