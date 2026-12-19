import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParitySaturationClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 2300000

theorem closed_facts (vs : System) (g : Equations) (hit : close vs=some g) :
    XORSAT.solve g=true ∧
    bad (basis (quotient vs g)) (names (quotient vs g)).length=false ∧
    ∀ a,g.Holds a → (learned vs g).Holds a := by
  have fixed := close_fixed vs
  rw [hit] at fixed
  change step vs g=some g at fixed
  unfold step at fixed
  dsimp only at fixed
  split at fixed
  · rename_i consistent
    split at fixed
    · contradiction
    · rename_i notBad
      refine ⟨consistent,Bool.eq_false_iff.mpr notBad,?_⟩
      have eq := Option.some.inj fixed
      intro a base
      exact ((extend_exact g (learned vs g) a).mp (eq.symm ▸ base)).2
  · contradiction

def runSystem (k : Nat) (vs : System) : Option Bool :=
  match close vs with
  | none => some false
  | some g => Kernel.runSystem k (quotient vs g)

theorem run_exact (k : Nat) (vs : System) (b : Bool) (hit : runSystem k vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  have inv := close_valid vs
  cases h : close vs with
  | none =>
    rw [h] at inv
    have eq : b=false := by simpa [runSystem,h] using hit.symm
    subst b
    exact iff_of_false (by decide) inv
  | some g =>
    rw [h] at inv
    have report : Kernel.runSystem k (quotient vs g)=some b := by simpa [runSystem,h] using hit
    exact (Kernel.run_exact k _ b report).trans (quotient_exact vs g inv.1)

#print axioms closed_facts
#print axioms run_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation

