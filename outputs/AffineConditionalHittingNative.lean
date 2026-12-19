import AffineConditionalHittingTransfer
import CslibFrontier.Computability.PolyTime.BitString.SmallBias

/-! Deterministic shared banks via powering masks, with uniform logarithmic-budget generation. -/
namespace BooleanWitnessAlgebra.Conditional

open Cslib Cslib.BitString Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

def bank (n k : Nat) : List (List Bool) := poweringMasks n (2 ^ (k+1))

def bankSupport (n k : Nat) : Finset (Finset (Fin n)) :=
  (bank n k).toFinset.image (fun row => supportOf (ofList n row))

theorem bank_size (n k : Nat) :
    (bank n k).length ≤ 4 * (n * 2 ^ (k+1) + 1)^2 ∧
      ∀ row ∈ bank n k, row.length = n := by
  exact (poweringMasks_size n (2 ^ (k+1))).2

theorem distinct_bank_size (n k : Nat) :
    (bankSupport n k).card ≤ 4 * (n * 2 ^ (k+1) + 1)^2 := by
  exact (Finset.card_image_le.trans (List.toFinset_card_le (bank n k))).trans (bank_size n k).1

theorem bank_hits (n k : Nat) : Hits (k+1) (bankSupport n k : Set (Finset (Fin n))) Set.univ := by
  classical
  let M := poweringMasks n (2 ^ (k+1))
  let make : Fin M.length → Fin n → Bool := fun i => ofList n (M.getD i [])
  let X := (PMF.uniformOfFintype (Fin M.length)).map make
  let ε : ℝ := 1 / ((2 ^ (k+1) : Nat) : ℝ)
  have small : IsSmallBias ε X := isSmallBias_poweringMasks n (by positivity)
  have budget : ((2 : ℝ)^(k+1) - 1) * ε < 1 := by
    dsimp [ε]
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hits := bias_hits_affine small (by positivity : 0 ≤ ε) budget
  intro tests width feasible
  obtain ⟨s,⟨w,source,rfl⟩,held⟩ := hits tests width feasible
  obtain ⟨i,_,built⟩ := (PMF.mem_support_map_iff make (PMF.uniformOfFintype (Fin M.length)) w).mp source
  refine ⟨supportOf w,?_,held⟩
  apply Finset.mem_image.mpr
  refine ⟨M.getD i [],List.mem_toFinset.mpr ?_,congrArg supportOf built⟩
  change M.getD i [] ∈ M
  rw [List.getD_eq_getElem M [] i.isLt]
  exact List.getElem_mem i.isLt

theorem bank_reusable (n k : Nat) : Reusable k (bankSupport n k) :=
  (reusable_univ_iff_hits _).mpr (bank_hits n k)

attribute [local irreducible] poweringMasks

private theorem powering_from {n scale : Nat → Nat}
    (width : ComputableInPolyTime n encUnary encUnary)
    (reciprocal : ComputableInPolyTime scale encUnary encUnary) :
    ComputableInPolyTime (fun a => poweringMasks (n a) (scale a)) encUnary (encList encBits) :=
  poweringMasks_polyTime.comp' (encMid := encPair encUnary encUnary) (width.prod reciprocal)

theorem bank_poly (k : Nat) :
    ComputableInPolyTime (fun n => bank n k) encUnary (encList encBits) := by
  unfold bank
  exact powering_from (n := id) (scale := fun _ => 2 ^ (k+1)) id' (const _)

def logCap (n : Nat) : Nat := Nat.log 2 (n+1)

def logarithmicBank (n : Nat) : List (List Bool) := bank n (logCap n)

private theorem log_scale (n : Nat) : 2 ^ (logCap n + 1) ≤ 2 * (n+1) := by
  have bound := Nat.pow_log_le_self 2 (show n+1 ≠ 0 from by omega)
  unfold logCap
  rw [pow_succ]
  omega

theorem logarithmicBank_size (n : Nat) :
    (logarithmicBank n).length ≤ 4 * (2*n*(n+1) + 1)^2 ∧
      ∀ row ∈ logarithmicBank n, row.length = n := by
  have growth : n * 2 ^ (logCap n + 1) ≤ 2*n*(n+1) := by
    have bound := Nat.mul_le_mul_left n (log_scale n)
    simpa only [← Nat.mul_assoc,Nat.mul_comm n 2] using bound
  refine ⟨(bank_size n (logCap n)).1.trans ?_, (bank_size n (logCap n)).2⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right growth 1) 2)

theorem logarithmicBank_poly : ComputableInPolyTime logarithmicBank encUnary (encList encBits) := by
  let n := id' (encIn := encUnary)
  let successor := unary_add' n (const 1)
  have exponent : ComputableInPolyTime (fun a => logCap a + 1) encUnary encUnary :=
    unary_add' (unary_log_two.comp successor) (const 1)
  have bound : ComputableInPolyTime (fun a => 2 * (a+1)) encUnary encUnary :=
    unary_mul' (const 2) successor
  have budget : ComputableInPolyTime (fun a => 2 ^ (logCap a+1)) encUnary encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp exponent) bound log_scale
  unfold logarithmicBank bank
  exact powering_from n budget

end BooleanWitnessAlgebra.Conditional
