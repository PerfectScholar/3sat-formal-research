import AffineConditionalSyndromeBasisComponentsNative
import ReplaySyndromeCoordinateComponents1647

namespace BooleanWitnessAlgebra.Conditional.Syndrome.BasisComponents.Replay

open Cslib Cslib.BitString
open CoordinateComponents.Replay (positive negative)
open scoped BigOperators

set_option maxHeartbeats 5200000
set_option maxRecDepth 18600

/-- Add the parity of the tail to the first coordinate. -/
def shear : Bits → Bits
  | [] => []
  | b :: rest => (b + rest.sum) :: rest

theorem shear_length (w : Bits) : (shear w).length = w.length := by
  cases w <;> rfl

theorem shear_involutive : Function.Involutive shear := by
  intro w
  cases w with
  | nil => rfl
  | cons b rest =>
    have zero : rest.sum + rest.sum = 0 := by cases rest.sum <;> rfl
    change ((b+rest.sum)+rest.sum) :: rest = b :: rest
    rw [add_assoc,zero,add_zero]

private def shearMap (m : Nat) : Word m →ₗ[Bool] Word m where
  toFun x i := if i.val = 0 then ∑ j : Fin m,x j else x i
  map_add' a b := by
    funext i
    by_cases h : i.val = 0 <;> simp [h,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    by_cases h : i.val = 0 <;> simp [h,Pi.smul_apply,Finset.mul_sum]

private theorem shear_read {m : Nat} (w : Bits) (width : w.length = m) :
    ofList m (shear w) = shearMap m (ofList m w) := by
  have sum_eq : (∑ j : Fin m,ofList m w j) = w.sum := by
    rw [← List.sum_ofFn,ofFn_ofList width]
  funext i
  change (shear w).getD i.val false = if i.val = 0 then
    ∑ j : Fin m,ofList m w j else w.getD i.val false
  rw [sum_eq]
  cases w with
  | nil => simp [shear,Bool.zero_eq_false]
  | cons b ws =>
    cases i.val <;> simp [shear,List.sum_cons]

theorem shearMap_involutive (m : Nat) : Function.Involutive (shearMap m) := by
  intro w
  have width : (List.ofFn w).length = m := List.length_ofFn
  have width' : (shear (List.ofFn w)).length = m := (shear_length _).trans width
  rw [← ofList_ofFn w,← shear_read _ width,← shear_read _ width',shear_involutive]

def mix (q : Instance) : Instance := (shear q.1,q.2.map (List.map shear))

def recovered (q : Instance) : Instance :=
  let norm := BasisComponents.normalize q
  transform norm (basis norm)

private def trace (q : Instance) :=
  let norm := BasisComponents.normalize q
  let bs := basis norm
  let decoded := transform norm bs
  (q.1.length,(CoordinateComponents.layout q.2).map List.length,
    decoded.1.length,(CoordinateComponents.layout decoded.2).map List.length,
    if inSpan bs norm.1 then CoordinateComponents.attempt decoded else some false)

theorem replay_mixed_connected :
    (CoordinateComponents.layout (mix (positive 3)).2).length = 1 := by decide +kernel

theorem replay_basis_recovers_three :
    (CoordinateComponents.layout (recovered (mix (positive 3))).2).map List.length = [2,2,2] := by
  decide +kernel

theorem replay_basis_decides_mixed :
    BasisComponents.attempt (mix (positive 3)) = some true ∧
      BasisComponents.attempt (mix (negative 3)) = some false := by
  decide +kernel

private def shiftedWithOnes (q : Instance) : Instance :=
  (q.1,q.2.map (List.map (List.map (!·))))

theorem replay_offsets_absorbed :
    (CoordinateComponents.layout (shiftedWithOnes (positive 3)).2).length = 1 ∧
      (CoordinateComponents.layout (recovered (shiftedWithOnes (positive 3))).2).map List.length = [2,2,2] ∧
      BasisComponents.attempt (shiftedWithOnes (positive 3)) = some true := by
  decide +kernel

#eval trace (mix (positive 3))
#eval trace (mix (negative 3))
#eval trace (mix (positive 14))
#eval trace (mix (negative 14))

end BooleanWitnessAlgebra.Conditional.Syndrome.BasisComponents.Replay

