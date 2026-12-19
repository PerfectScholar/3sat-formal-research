import ResidualNAEQuadraticCliqueFiveSpectrum

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary

open Iteration (evalInteger)
open scoped BigOperators

set_option maxHeartbeats 4200000

def integral (m : Profile) : Bool :=
  (numerator m origin % 16 == 0) && edgePairs.all (fun e => numerator m (pairMask e) % 16 == 0)

def scale (m : Profile) : Int := if integral m then 1 else 2

def coefficient (m : Profile) (k : State) : Int :=
  numerator m k / (if integral m then 16 else 8)

def emit (p : Names) (m : Profile) : Energy :=
  (coefficient m origin,edgePairs.map (fun e => ((names p e.1,names p e.2),coefficient m (pairMask e))))

theorem scale_cases (m : Profile) : scale m = 1 ∨ scale m = 2 := by
  cases h : integral m <;> simp [scale,h]

theorem scale_positive (m : Profile) : 0 < scale m := by
  rcases scale_cases m with h | h <;> rw [h] <;> decide

private theorem coefficient_exact (m : Profile) (k : State) (h₈ : numerator m k % 8 = 0)
    (h₁₆ : integral m = true → numerator m k % 16 = 0) :
    16*coefficient m k = scale m*numerator m k := by
  cases h : integral m with
  | false => simp only [coefficient,scale,h,Bool.false_eq_true,ite_false]; omega
  | true =>
    have good := h₁₆ h
    simp only [coefficient,scale,h,ite_true,one_mul]
    omega

private theorem coefficients_agree (m : Profile) (degree : vanishes m = true)
    (parity : ∀ s t, read m s % 2 = read m t % 2) (k : State) :
    16*coefficient m k = scale m*numerator m k := by
  by_cases h : k = origin
  · subst k
    exact coefficient_exact _ _ (constant_numerator_divisible m degree parity)
      (fun h => beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
  · by_cases e : ∃ e ∈ edgePairs, pairMask e = k
    · obtain ⟨e,he,rfl⟩ := e
      have paired : e ∈ pairs := by rw [← edgePairs_set]; simpa using he
      exact coefficient_exact _ _ (pair_numerator_divisible m degree parity paired)
        (fun h => beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he))
    · have inside : k ∈ highMasks := by
        have cover : ∀ k : State, k = origin ∨ (∃ e ∈ edgePairs, pairMask e = k) ∨ k ∈ highMasks := by
          intro k
          rcases k with ⟨_ | _,_ | _,_ | _,_ | _⟩ <;> decide
        exact ((cover k).resolve_left h).resolve_left e
      have z := beq_iff_eq.mp (List.all_eq_true.mp degree k inside)
      exact coefficient_exact _ _ (by simp [z]) (fun _ => by simp [z])

theorem exact_fit (m : Profile) (degree : vanishes m = true)
    (parity : ∀ s t, read m s % 2 = read m t % 2) (s : Pins) :
    quadratic (coefficient m origin) (weightsOf (coefficient m)) s =
      scale m*read m (relativePins s) := by
  have zero (k : State) (h : k ∈ highMasks) : coefficient m k = 0 := by
    simp [coefficient,beq_iff_eq.mp (List.all_eq_true.mp degree k h)]
  rw [spectrum_quadratic _ zero]
  have eq : (fun k => 16*coefficient m k) = fun k => scale m*numerator m k :=
    funext (coefficients_agree m degree parity)
  have compared := congrArg (fun f => spectrum f (relativePins s)) eq
  simp only [spectrum_mul,reconstruct] at compared
  rw [mul_left_comm (scale m) 16] at compared
  omega

theorem emit_value (p : Names) (m : Profile) (a : Nat → Bool) :
    (emit p m).1 + evalInteger (emit p m).2 a =
      quadratic (coefficient m origin) (weightsOf (coefficient m)) (fun i => a (names p i)) := by
  simp only [emit,evalInteger,List.map_map,Function.comp_def,quadratic,weightsOf,sum_pairs]

theorem emit_exact (p : Names) (m : Profile) (degree : vanishes m = true)
    (parity : ∀ s t, read m s % 2 = read m t % 2) (a : Nat → Bool) :
    (emit p m).1 + evalInteger (emit p m).2 a = scale m*read m (relative p a) := by
  rw [emit_value,exact_fit m degree parity,relative_eq]

theorem emit_mass (p : Names) (distinct : Function.Injective (names p)) (m : Profile) {xs : List Coupling}
    (degree : vanishes m = true) (parity : ∀ s t, read m s % 2 = read m t % 2)
    (minima : ∀ s : Pins, IsConditionalMinimum (names p) s xs (read m (relativePins s))) :
    Budget.mass (emit p m) ≤ (scale m).natAbs * Budget.edgeMass xs := by
  have h := conditional_quadratic_mass distinct (scale_positive m) minima (exact_fit m degree parity)
  simpa only [emit,Budget.mass,Budget.edgeMass,List.map_map,Function.comp_def,sum_pairs,weightsOf] using h

theorem integral_of_mixed (m : Profile) (degree : vanishes m = true)
    (mixed : ∀ i j : Port, i < j → secondDiff (fun p => read m (relativePins p)) i j % 4 = 0) :
    integral m = true := by
  have every {e : Port × Port} (he : e ∈ pairs) : numerator m (pairMask e) % 16 = 0 := by
    have order := (Finset.mem_filter.mp he).2
    have eq := quadratic_secondDiff (numerator m origin) (weightsOf (numerator m)) order
    simp only [secondDiff,unscaled_synthesis m degree,weightsOf] at eq
    have known := mixed e.1 e.2 order
    simp only [secondDiff] at known
    have arithmetic {x y z k w : Int} (equal : 16*x + 16*k - 16*y - 16*z = 4*w)
        (modulo : (x+k-y-z) % 4 = 0) : w % 16 = 0 := by omega
    exact arithmetic eq known
  have pairSum : (∑ e ∈ pairs, numerator m (pairMask e)) % 16 = 0 := by
    apply Int.dvd_iff_emod_eq_zero.mp
    exact Finset.dvd_sum (fun e he => Int.dvd_iff_emod_eq_zero.mpr (every he))
  have value := unscaled_synthesis m degree zeroPins
  simp only [quadratic,zeroPins,weightsOf,beq_self_eq_true,intSpin,ite_true] at value
  have zero : numerator m origin % 16 = 0 := by omega
  apply Bool.and_eq_true_iff.mpr
  refine ⟨beq_iff_eq.mpr zero,List.all_eq_true.mpr (fun e he => beq_iff_eq.mpr (every ?_))⟩
  rw [← edgePairs_set]
  simpa using he

#print axioms exact_fit
#print axioms emit_exact
#print axioms emit_mass
#print axioms integral_of_mixed

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary
