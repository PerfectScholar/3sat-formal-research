import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityEchelon

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation (Scoped)
set_option maxHeartbeats 2000000

def newRows (vs : System) : Equations := Saturation.normalize (names vs) (rowRows (rows vs))

theorem new_rows_sound (vs : System) (a : Nat→Bool) (fit : Satisfies vs a) : (newRows vs).Holds a := by
  refine Saturation.normalize_sound _ _ (List.nodup_dedup _) ?_ a (row_rows_sound _ a ((rows_exact vs a).mpr fit))
  intro e em x xm
  exact rows_names vs (Saturation.row_scope (rows vs) e em xm)

def initial (vs : System) : Equations := Saturation.extend (Saturation.initial vs) (newRows vs)

theorem initial_invariant (vs : System) : Saturation.Invariant vs (initial vs) := by
  have prior := Saturation.initial_invariant vs
  refine ⟨?_,Saturation.extend_scoped _ _ _ prior.2.1 (Saturation.normalize_scoped _ _ (List.nodup_dedup _)),
    Saturation.extend_compact _ _ prior.2.2⟩
  intro a fit
  exact (Saturation.extend_exact _ _ a).mpr ⟨prior.1 a fit,new_rows_sound vs a fit⟩

def close (vs : System) : Option Equations :=
  (Saturation.tick vs)^[(names vs).length+2] (some (initial vs))

theorem close_valid (vs : System) : Saturation.Valid vs (close vs) :=
  Saturation.iterate_valid _ _ _ (initial_invariant vs)

theorem close_fixed (vs : System) : Saturation.tick vs (close vs)=close vs :=
  Saturation.iterate_fixed _ _ _ (initial_invariant vs) (by simp [Saturation.measure])

def runSystem (k : Nat) (vs : System) : Option Bool :=
  match close vs with
  | none => some false
  | some g => Kernel.runSystem k (Saturation.quotient vs g)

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
    have report : Kernel.runSystem k (Saturation.quotient vs g)=some b := by simpa [runSystem,h] using hit
    exact (Kernel.run_exact k _ b report).trans (Saturation.quotient_exact vs g inv.1)

#print axioms new_rows_sound
#print axioms initial_invariant
#print axioms close_valid
#print axioms close_fixed
#print axioms run_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon


