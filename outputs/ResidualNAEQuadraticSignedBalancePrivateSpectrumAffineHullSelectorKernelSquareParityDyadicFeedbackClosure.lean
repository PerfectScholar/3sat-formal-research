import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicFeedback

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation (compacted_length_le)
set_option maxHeartbeats 2000000

def tick (vs : System) (state : Option Equations) : Option Equations := state.bind (step vs)

theorem tick_valid (vs : System) (state : Option Equations) (inv : Saturation.Valid vs state) :
    Saturation.Valid vs (tick vs state) := by
  cases state with
  | none => exact inv
  | some g =>
    cases h : step vs g with
    | none => simpa [tick,h,Saturation.Valid] using step_none vs g inv.1 h
    | some after => simpa [tick,h,Saturation.Valid] using (step_some vs g after inv h).1

theorem tick_decreases (vs : System) (state : Option Equations) (inv : Saturation.Valid vs state)
    (changed : tick vs state≠state) : Saturation.measure vs (tick vs state)<Saturation.measure vs state := by
  cases state with
  | none => exact False.elim (changed rfl)
  | some g =>
    have bound := compacted_length_le inv.2.1 inv.2.2
    cases h : step vs g with
    | none => simp [tick,h,Saturation.measure]; omega
    | some after =>
      have info := step_some vs g after inv h
      rcases info.2 with same|more
      · exact False.elim (changed (by simp [tick,h,same]))
      · have bound' := compacted_length_le info.1.2.1 info.1.2.2
        simp [tick,h,Saturation.measure]
        omega

theorem iterate_valid (vs : System) (state : Option Equations) (n : Nat) (inv : Saturation.Valid vs state) :
    Saturation.Valid vs ((tick vs)^[n] state) := by
  induction n with
  | zero => exact inv
  | succ n ih => rw [Function.iterate_succ_apply']; exact tick_valid _ _ ih

theorem fixed_iterate (vs : System) (state : Option Equations) (n : Nat) (fixed : tick vs state=state) :
    (tick vs)^[n] state=state := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]

theorem iterate_fixed (vs : System) (state : Option Equations) (n : Nat) (inv : Saturation.Valid vs state)
    (enough : Saturation.measure vs state≤n) : tick vs ((tick vs)^[n] state)=(tick vs)^[n] state := by
  induction n generalizing state with
  | zero =>
    cases state with
    | none => rfl
    | some g =>
      have bound := compacted_length_le inv.2.1 inv.2.2
      simp [Saturation.measure] at enough
      omega
  | succ n ih =>
    by_cases fixed : tick vs state=state
    · rw [fixed_iterate vs state (n+1) fixed,fixed]
    · have smaller := tick_decreases vs state inv fixed
      rw [Function.iterate_succ_apply]
      exact ih (tick vs state) (tick_valid vs state inv) (by omega)

def close (vs : System) : Option Equations :=
  (tick vs)^[(names vs).length+2] (some (Precision.initial vs))

theorem close_valid (vs : System) : Saturation.Valid vs (close vs) := iterate_valid _ _ _ (Precision.initial_invariant vs)

theorem close_fixed (vs : System) : tick vs (close vs)=close vs :=
  iterate_fixed _ _ _ (Precision.initial_invariant vs) (by simp [Saturation.measure])

theorem closed_dyadic (vs : System) (g : Equations) (h : close vs=some g)
    (a : Nat→Bool) (base : g.Holds a) :
    let q := Saturation.quotient vs g
    ∀ k,∃ z,Dyadic.Matches z (fun i=>productPaint a ((names q).getD i 0)) ∧
      ∀ r∈Precision.compile q,Dyadic.Holds (names q).length k r z := by
  have fixed := close_fixed vs
  rw [h] at fixed
  exact step_fixed_dyadic vs g fixed a base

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

#print axioms tick_valid
#print axioms tick_decreases
#print axioms iterate_fixed
#print axioms close_valid
#print axioms close_fixed
#print axioms closed_dyadic
#print axioms run_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback

