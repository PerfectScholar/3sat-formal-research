import ResidualHornRawParityControls

/-! Sublinear exponents survive polynomial preprocessing and a parameter
bound, even when neither the exponent nor the prefactor is monotone. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Sublinear

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

def IsSublinear (g : Nat → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀, ∀ k ≥ k₀, g k ≤ ε * k

noncomputable def prefixMax (g : Nat → ℝ) (k : Nat) : ℝ :=
  (Finset.range (k+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun i => max (g i) 0)

theorem le_prefixMax (g : Nat → ℝ) {r k : Nat} (within : r ≤ k) :
    max (g r) 0 ≤ prefixMax g k := by
  unfold prefixMax
  exact Finset.le_sup' (fun i : Nat => max (g i) 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le within))

theorem prefixMax_nonnegative (g : Nat → ℝ) (k : Nat) : 0 ≤ prefixMax g k :=
  (le_max_right (g k) 0).trans (le_prefixMax g le_rfl)

theorem prefixMax_sublinear {g : Nat → ℝ} (small : IsSublinear g) : IsSublinear (prefixMax g) := by
  intro ε positive
  obtain ⟨cutoff,tail⟩ := small ε positive
  refine ⟨max cutoff ⌈prefixMax g cutoff / ε⌉₊,fun k hk => ?_⟩
  have room : (⌈prefixMax g cutoff / ε⌉₊ : ℝ) ≤ k :=
    Nat.cast_le.mpr ((le_max_right _ _).trans hk)
  have early : prefixMax g cutoff ≤ ε * (k : ℝ) := by
    have h := (Nat.le_ceil (prefixMax g cutoff / ε)).trans room
    simpa only [mul_comm (k : ℝ) ε] using (div_le_iff₀ positive).mp h
  unfold prefixMax
  apply (Finset.sup'_le_iff _ _).mpr
  intro r observed
  have inside := Nat.lt_succ_iff.mp (Finset.mem_range.mp observed)
  by_cases large : cutoff ≤ r
  · exact max_le ((tail r large).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr inside) positive.le))
      (by positivity)
  · exact (le_prefixMax g (by omega : r ≤ cutoff)).trans early

theorem affine_sublinear {g : Nat → ℝ} (small : IsSublinear g) (d e : Nat) :
    IsSublinear (fun k => (d : ℝ) + (e : ℝ) * g k) := by
  intro ε positive
  let δ : ℝ := ε / (2 * ((e : ℝ) + 1))
  have posδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨cutoff,tail⟩ := small δ posδ
  refine ⟨max cutoff ⌈2 * (d : ℝ) / ε⌉₊,fun k hk => ?_⟩
  have room : (⌈2 * (d : ℝ) / ε⌉₊ : ℝ) ≤ k :=
    Nat.cast_le.mpr ((le_max_right _ _).trans hk)
  have first : (d : ℝ) ≤ ε * k / 2 := by
    have h := (div_le_iff₀ positive).mp ((Nat.le_ceil (2 * (d : ℝ) / ε)).trans room)
    linarith
  have factor : (e : ℝ) * δ ≤ ε / 2 := by
    dsimp [δ]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have second : (e : ℝ) * g k ≤ ε * k / 2 := by
    calc
      _ ≤ (e : ℝ) * (δ * k) := mul_le_mul_of_nonneg_left (tail k ((le_max_left _ _).trans hk)) (by positivity)
      _ = ((e : ℝ) * δ) * k := by ring
      _ ≤ ε / 2 * k := mul_le_mul_of_nonneg_right factor (by positivity)
      _ = _ := by ring
  linarith

noncomputable def factorEnvelope (f g : Nat → ℝ) (C : ℝ) (k : Nat) : ℝ :=
  1 + ∑ r ∈ Finset.range (k+1), |f r| * C ^ max (g r) 0

private theorem lift_running_bound (f g : Nat → ℝ) {d e k r : Nat} (within : r ≤ k)
    {C N M : ℝ} (hC : 1 ≤ C) (hN : 1 ≤ N) (hM : 1 ≤ M) (outputSize : M ≤ C * N ^ e) :
    N ^ d + f r * M ^ g r ≤
      factorEnvelope f g C k * N ^ ((d : ℝ) + (e : ℝ) * prefixMax g k) := by
  let w := max (g r) 0
  let exponent := (d : ℝ) + (e : ℝ) * prefixMax g k
  have out : M ^ g r ≤ C ^ w * N ^ ((e : ℝ) * w) := by
    calc
      _ ≤ M ^ w := Real.rpow_le_rpow_of_exponent_le hM (le_max_left _ _)
      _ ≤ (C * N ^ e) ^ w := Real.rpow_le_rpow (by linarith) outputSize (le_max_right _ _)
      _ = _ := by
        rw [Real.mul_rpow (by linarith) (by positivity),Real.rpow_mul (by linarith),Real.rpow_natCast]
  have exponentD : (d : ℝ) ≤ exponent := by
    dsimp [exponent]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (prefixMax_nonnegative g k))
  have exponentW : (e : ℝ) * w ≤ exponent := by
    have wLe : w ≤ prefixMax g k := le_prefixMax g within
    exact (mul_le_mul_of_nonneg_left wLe (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  have red : N ^ d ≤ N ^ exponent := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN exponentD
  have coeff : |f r| * C ^ w ≤ ∑ i ∈ Finset.range (k+1), |f i| * C ^ max (g i) 0 :=
    Finset.single_le_sum (f := fun i : Nat => |f i| * C ^ max (g i) 0)
      (fun i hi => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le within))
  have after : f r * M ^ g r ≤ (|f r| * C ^ w) * N ^ exponent := by
    calc
      _ ≤ |f r| * M ^ g r := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |f r| * (C ^ w * N ^ ((e : ℝ) * w)) := mul_le_mul_of_nonneg_left out (abs_nonneg _)
      _ = (|f r| * C ^ w) * N ^ ((e : ℝ) * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN exponentW) (by positivity)
  calc
    _ ≤ N ^ exponent + (|f r| * C ^ w) * N ^ exponent := add_le_add red after
    _ ≤ N ^ exponent + (∑ i ∈ Finset.range (k+1), |f i| * C ^ max (g i) 0) * N ^ exponent :=
      add_le_add (le_refl (N ^ exponent))
        (mul_le_mul_of_nonneg_right coeff (by positivity : 0 ≤ N ^ exponent))
    _ = _ := by unfold factorEnvelope; rw [add_mul,one_mul]

/-- Only running time and correctness along the reduction image are required. -/
theorem pullback {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {source : α → β} {paramA : α → Nat} {paramB : β → Nat}
    (poly : ComputableInPolyTime source encA encB)
    (parameter : ∀ a, paramB (source a) ≤ paramA a)
    {answer : β → Bool} {time space : β → Nat} (machine : ComputableInO answer encB encBool time space)
    (correct : ∀ a,a ∈ A ↔ answer (source a) = true)
    {f g : Nat → ℝ} (small : IsSublinear g)
    (bound : ∀ a,(time (source a) : ℝ) ≤ f (paramB (source a)) *
      (((encB (source a)).length : ℝ)+1) ^ g (paramB (source a))) :
    ∃ F G : Nat → ℝ, IsSublinear G ∧ DecidableInTimeO A encA
      (fun a => F (paramA a) * (((encA a).length : ℝ)+1) ^ G (paramA a)) := by
  obtain ⟨d,e,red⟩ := poly.exists_degree
  obtain ⟨c,outputLength⟩ := red.2
  let C : ℝ := (c : ℝ) + 1
  have hC : 1 ≤ C := by simp [C]
  refine ⟨factorEnvelope f g C,fun k => (d : ℝ)+(e : ℝ)*prefixMax g k,
    affine_sublinear (prefixMax_sublinear small) d e,?_⟩
  refine DecidableInTimeO.of_computableInO (machine.comp red.inO) correct (fun a => ?_)
  let N : ℝ := ((encA a).length : ℝ)+1
  let M : ℝ := ((encB (source a)).length : ℝ)+1
  have hN : 1 ≤ N := by simp [N]
  have hM : 1 ≤ M := by simp [M]
  have lengthNat : (encB (source a)).length + 1 ≤ (c+1) * ((encA a).length+1)^e := by
    rw [Nat.add_mul,Nat.one_mul]
    exact add_le_add (outputLength a) (Nat.one_le_pow _ _ (by omega))
  have lengthReal : M ≤ C * N ^ e := by
    dsimp [M,C,N]
    exact_mod_cast lengthNat
  have total := lift_running_bound (d := d) (e := e) f g (parameter a) hC hN hM lengthReal
  push_cast
  exact (add_le_add (le_refl (N ^ d)) (bound a)).trans total

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Sublinear
