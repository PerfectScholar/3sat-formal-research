import AffineConditionalSyndromeFiberPairLinear
import AffineConditionalSyndromeJointDense

/-! Recover a sound saturation test by charging one certified pair intersection once. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.BitString
open scoped BigOperators

def rebate (R n r k s : Nat) : Nat := (2^r-n) * (2^s-k) * 2^(R-(r+s))

def credit (xs : Blocks) (ij : Nat × Nat) : Nat :=
  let gs := bases xs
  rebate (rankTotal xs) (xs.getD ij.1 []).length (gs.getD ij.1 []).length
    (xs.getD ij.2 []).length (gs.getD ij.2 []).length

def creditEligible (xs : Blocks) (ij : Nat × Nat) : Bool :=
  decide (ij.1 < ij.2) && pairRedundant (bases xs) ij &&
    decide (expense xs < 2 ^ rankTotal xs + credit xs ij)

def recognizesOverlap (m : Nat) (bs : Blocks) : Bool :=
  let xs := normalized m bs
  let gs := bases xs
  redundant gs && (RePair.candidates gs.length).any (creditEligible xs)

theorem local_pair_scale {m : Nat} (xs : Blocks)
    (localCard : ∀ i : Fin (bases xs).length,
      Nat.card (LocalSpace m (bases xs) i) = 2 ^ (bases xs)[i.val].length)
    (i j : Fin (bases xs).length) (distinct : i ≠ j) :
    (Nat.card (LocalSpace m (bases xs) i) * Nat.card (LocalSpace m (bases xs) j)) *
      2 ^ (rankTotal xs - ((bases xs)[i.val].length + (bases xs)[j.val].length)) = 2 ^ rankTotal xs := by
  let gs := bases xs
  have total : (∑ k : Fin gs.length, gs[k.val].length) = rankTotal xs := by
    unfold rankTotal
    rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  have enough : gs[i.val].length + gs[j.val].length ≤ rankTotal xs := by
    have pair : (∑ k ∈ ({i,j} : Finset (Fin gs.length)), gs[k.val].length) =
        gs[i.val].length + gs[j.val].length :=
      Finset.sum_pair distinct
    rw [← total,← pair]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [localCard i,localCard j,← pow_add,← pow_add,Nat.add_sub_of_le enough]

theorem normalized_overlap_cover {m : Nat} {bs : Blocks} (ok : recognizesOverlap m bs = true) (z : Word m) :
    z ∈ choices m (normalized m bs) ↔ z ∈ span m (bases (normalized m bs)).flatten := by
  apply normalized_cover_using z
  dsimp only
  intro allowed sizes localCard wide inside
  let xs := normalized m bs
  let gs := bases xs
  let R := rankTotal xs
  have checks := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨p,q⟩,listed,pass⟩ := List.any_eq_true.mp checks.2
  have bounds := RePair.candidate_iff.mp listed
  let i : Fin gs.length := ⟨p,bounds.1⟩
  let j : Fin gs.length := ⟨q,bounds.2⟩
  have tests := Bool.and_eq_true_iff.mp pass
  have rankTests := Bool.and_eq_true_iff.mp tests.1
  have order : p < q := of_decide_eq_true rankTests.1
  have different : i ≠ j := fun equal => (Nat.ne_of_lt order) (congrArg Fin.val equal)
  let weight (k : Fin gs.length) := 2 ^ (R - gs[k.val].length)
  let W := 2 ^ (R - (gs[i.val].length + gs[j.val].length))
  have room : (∑ k : Fin gs.length, (Nat.card (LocalSpace m gs k) - (allowed k).card) * weight k) <
      2 ^ R + (Nat.card (LocalSpace m gs i) - (allowed i).card) *
        (Nat.card (LocalSpace m gs j) - (allowed j).card) * W := by
    rw [show (∑ k : Fin gs.length, (Nat.card (LocalSpace m gs k) - (allowed k).card) * weight k) =
      expense xs from expense_exact xs allowed sizes localCard]
    rw [localCard i,localCard j,sizes i,sizes j]
    have accepted : expense xs < 2 ^ R + credit xs (p,q) := of_decide_eq_true tests.2
    change expense xs < 2 ^ R + rebate R (xs.getD p []).length (gs.getD p []).length
      (xs.getD q []).length (gs.getD q []).length at accepted
    rw [List.getD_eq_getElem gs [] bounds.1,List.getD_eq_getElem gs [] bounds.2] at accepted
    exact accepted
  exact cover_fibre_pair z inside wide checks.1 i j different rankTests.2 allowed weight (2 ^ R) W
    (local_scale xs localCard) (local_pair_scale xs localCard i j different) room

theorem joint_overlap_cover {m : Nat} {bs : Blocks} (ok : recognizesOverlap m bs = true) (z : Word m) :
    z ∈ choices m bs ↔ z + (bs.map (ofList m ∘ DensePair.anchor)).sum ∈
      span m (bases (normalized m bs)).flatten :=
  (shift_choices m bs z).trans (normalized_overlap_cover ok _)

def askOverlap (q : Instance) : Option Bool :=
  if recognizesOverlap q.1.length q.2 then some (checkSpan q)
  else none

theorem askOverlap_exact {q : Instance} {b : Bool} (ok : askOverlap q = some b) :
    b = true ↔ RePair.HasSum q := by
  unfold askOverlap at ok
  split at ok
  · rename_i cleared
    cases ok
    change _ ↔ ofList q.1.length q.1 ∈ choices q.1.length q.2
    unfold checkSpan
    rw [inSpan_exact,length_listXor,xor_read,List.map_cons,List.sum_cons,List.map_map]
    exact (joint_overlap_cover cleared _).symm
  · contradiction

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
