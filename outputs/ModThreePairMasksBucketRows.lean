import ModThreePairMasksBucketSolve

/-! Binary clauses and affine masks share the same dense representation.
A projected clause can therefore feed a subsequent affine projection. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Sweep

open Cslib.Logic.PL
open Peel (reads owners erase Accepts)

set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

def signed (l : Literal Nat) : F := if l.2 then 1 else -1

def deposit (i : Nat) (l : Literal Nat) : F := if l.1 == i then signed l else 0

def row (n : Nat) (c : Clause Nat) : Row :=
  ⟨(List.range n).map (fun i => (c.map (deposit i)).sum),
    1 - (c.map (fun l => bit (!l.2))).sum⟩

theorem row_width (n : Nat) (c : Clause Nat) : (row n c).coeffs.length = n := by
  simp [row]

private theorem lit_affine (a : Nat → Bool) (l : Literal Nat) :
    signed l * bit (a l.1) + bit (!l.2) = bit (l.eval a) := by
  rcases l with ⟨i,s⟩
  cases s <;> cases h : a i <;> simp [signed,Literal.eval,bit,h]

private theorem score_exact {n : Nat} {c : Clause Nat} (bounded : ∀ l ∈ c,l.1 < n)
    (a : Nat → Bool) :
    value (row n c) (seed n a) = (c.map (fun l => bit (l.eval a))).sum - 1 := by
  unfold row seed value
  dsimp only
  rw [Contract.dot_columns deposit]
  have all :
      (c.map (fun l => ((List.range n).map (fun i => deposit i l * bit (a i))).sum)).sum +
        (c.map (fun l => bit (!l.2))).sum = (c.map (fun l => bit (l.eval a))).sum := by
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    have hit := Contract.one_column (List.range n) a List.nodup_range
      (List.mem_range.mpr (bounded l hl)) (signed l)
    simp only [deposit]
    rw [hit,lit_affine]
  rw [← all]
  ring

private theorem two_bit_score : ∀ x y : Bool,
    bit x + bit y - 1 ≠ (2 : F) ↔ (x || y) = true := by decide +kernel

theorem row_exact {n : Nat} {c : Clause Nat} (bounded : ∀ l ∈ c,l.1 < n) (cap : c.length ≤ 2)
    (a : Nat → Bool) : value (row n c) (seed n a) ≠ 2 ↔ c.eval a = true := by
  rw [score_exact bounded]
  have zero : bit false = 0 := rfl
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
  · simpa only [List.map_nil,List.sum_nil,Clause.eval_nil,Bool.false_eq_true,zero,add_zero,Bool.or_false]
      using two_bit_score false false
  · simpa only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,Clause.eval_cons,
      Clause.eval_nil,Bool.or_false,zero] using two_bit_score (x.eval a) false
  · simpa only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,Clause.eval_cons,
      Clause.eval_nil,Bool.or_false] using two_bit_score (x.eval a) (y.eval a)
  · simp at cap

theorem row_unread {n i : Nat} {c : Clause Nat} (notUsed : ∀ l ∈ c,l.1 ≠ i) :
    reads (row n c) i = false := by
  unfold reads row
  dsimp only
  have all : c.map (deposit i) = c.map (fun _ => 0) := by
    apply List.map_congr_left
    intro l hl
    simp [deposit,notUsed l hl]
  by_cases fits : i < n
  · have eq : ((List.range n).map fun j => (List.map (deposit j) c).sum).getD i 0 =
        (c.map (deposit i)).sum := by
      have hi : i < ((List.range n).map fun j => (List.map (deposit j) c).sum).length := by simpa using fits
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem_range]
    rw [eq,all]
    simp
  · have hi : ((List.range n).map fun j => (List.map (deposit j) c).sum).length ≤ i := by
      simpa using Nat.le_of_not_lt fits
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hi]

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Sweep
