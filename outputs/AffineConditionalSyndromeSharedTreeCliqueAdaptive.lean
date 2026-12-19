import AffineConditionalSyndromeSharedTreeCliqueLower
import AffineConditionalSyndromeSharedTreeRank

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique

open Turing.MultiTapeTM

set_option maxHeartbeats 1600000

theorem emitted_clique_budget {n : Nat} (positive : 0 < n) {tree : Tree}
    (leaves : tree.blocks.Perm (blocks (3*n))) :
    (encTape (tree.emit [])).length + 1 ≤ 13000 * n^5 := by
  have square : 1 ≤ n^2 := Nat.one_le_pow _ _ positive
  have cube : 1 ≤ n^3 := Nat.one_le_pow _ _ positive
  have fourth : 1 ≤ n^4 := Nat.one_le_pow _ _ positive
  have fifth : 1 ≤ n^5 := Nat.one_le_pow _ _ positive
  have width : (encBits (zero (3*n))).length = (3*n)*(3*n) := by simp [zero,encBits_apply]
  have data := encoding_bound (3*n)
  change (encPair encBits encBlocks (zero (3*n),blocks (3*n))).length ≤ _ at data
  rw [length_encPair] at data
  change 2*(encBits (zero (3*n))).length+1+(encBlocks (blocks (3*n))).length ≤ _ at data
  rw [width] at data
  have blockBound : (encBlocks (blocks (3*n))).length ≤ 500*n^4 := by
    calc
      _ ≤ (3*n)*(2*((3*n+1)*(2*((3*n)*(3*n))+1))+1) := by omega
      _ ≤ (3*n)*(2*((4*n)*(19*n^2))+n^3) := by
        gcongr
        · omega
        · nlinarith
      _ ≤ 500*n^4 := by ring_nf; omega
  have total : tree.blocks.length = 3*n := leaves.length_eq.trans (blocks_length _)
  have input : (encBlocks tree.blocks).length = (encBlocks (blocks (3*n))).length := by
    have perm : (tree.blocks.flatMap (frame ∘ encOptions)).Perm
        ((blocks (3*n)).flatMap (frame ∘ encOptions)) :=
      leaves.flatMap (fun _ _ => List.Perm.refl _)
    exact perm.length_eq
  have emitted := tree.emit_size []
  rw [total,input] at emitted
  change (encTape (tree.emit [])).length ≤ (2*(3*n))*(4*(encBlocks (blocks (3*n))).length+7) at emitted
  calc
    _ ≤ (2*(3*n))*(4*(encBlocks (blocks (3*n))).length+7)+1 := Nat.add_le_add_right emitted 1
    _ ≤ (2*(3*n))*(4*(500*n^4)+7*n^4)+n^5 := by gcongr; omega
    _ ≤ 13000*n^5 := by ring_nf; omega

private theorem fifth_step {n : Nat} (enough : 8 ≤ n) : (n+1)^5 ≤ 2*n^5 := by
  have mul : 8*(n+1) ≤ 9*n := by omega
  have compare : (8^5 : Nat)*(n+1)^5 ≤ 8^5*(2*n^5) := calc
    _ = (8*(n+1))^5 := (mul_pow ..).symm
    _ ≤ (9*n)^5 := Nat.pow_le_pow_left mul 5
    _ = 9^5*n^5 := mul_pow ..
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
  exact Nat.le_of_mul_le_mul_left compare (by decide)

private theorem polynomial_below_power {n : Nat} (enough : 64 ≤ n) : 13000*n^5 < 2^n := by
  induction n, enough using Nat.le_induction with
  | base => decide
  | succ n bound ih =>
    calc
      _ ≤ 13000*(2*n^5) := Nat.mul_le_mul_left _ (fifth_step (by omega))
      _ = 2*(13000*n^5) := by ring
      _ < 2*2^n := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = _ := by rw [pow_succ,Nat.mul_comm]

theorem adaptive_declines {n : Nat} (large : 64 ≤ n) {tree : Tree}
    (leaves : tree.blocks.Perm (blocks (3*n))) :
    adaptive (zero (3*n),tree.emit []) = none := by
  have positive : 0 < n := by omega
  have cap : (encTape (tree.emit [])).length+1 < 2^n :=
    (emitted_clique_budget positive leaves).trans_lt (polynomial_below_power large)
  unfold adaptive
  rw [execute_tree]
  exact every_tree_declines positive cap leaves

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique
