import AffineConditionalSyndromeFiberForestLinear
import AffineConditionalSyndromeOverlapDense

/-! Select each event's largest certified overlap with an earlier event. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.BitString
open scoped BigOperators

def edgeCredit (xs : Blocks) (i j : Nat) : Nat :=
  if pairRedundant (bases xs) (i,j) then credit xs (i,j) else 0

def incoming (xs : Blocks) (j : Nat) : Nat :=
  ((List.range j).map fun i => edgeCredit xs i j).foldl max 0

def forestCredit (xs : Blocks) : Nat :=
  ((List.range (bases xs).length).map (incoming xs)).sum

def recognizesForest (m : Nat) (bs : Blocks) : Bool :=
  let xs := normalized m bs
  redundant (bases xs) && decide (expense xs < 2 ^ rankTotal xs + forestCredit xs)

theorem incoming_spec (xs : Blocks) (j : Nat) :
    incoming xs j = 0 ∨ ∃ i < j, pairRedundant (bases xs) (i,j) = true ∧ incoming xs j = credit xs (i,j) := by
  by_cases zero : incoming xs j = 0
  · exact Or.inl zero
  · right
    have asMax : incoming xs j = ((List.range j).map (fun i => edgeCredit xs i j)).max?.getD 0 := by
      simp only [incoming,List.foldl_max,zero_max]
    cases eq : ((List.range j).map (fun i => edgeCredit xs i j)).max? with
    | none =>
      simp [eq] at asMax
      exact (zero asMax).elim
    | some value =>
      obtain ⟨i,used,edge⟩ := List.mem_map.mp (List.max?_mem eq)
      have picked : incoming xs j = edgeCredit xs i j := by simpa [eq,← edge] using asMax
      by_cases tested : pairRedundant (bases xs) (i,j) = true
      · exact ⟨i,List.mem_range.mp used,tested,by simpa [edgeCredit,tested] using picked⟩
      · exact (zero (by simpa [edgeCredit,tested] using picked)).elim

theorem edge_le_incoming {xs : Blocks} {i j : Nat} (earlier : i < j)
    (joint : pairRedundant (bases xs) (i,j) = true) : credit xs (i,j) ≤ incoming xs j := by
  have used : edgeCredit xs i j ∈ (List.range j).map (fun i => edgeCredit xs i j) :=
    List.mem_map_of_mem (List.mem_range.mpr earlier)
  have least := List.le_max?_getD_of_mem (k := 0) used
  simpa only [incoming,List.foldl_max,zero_max,edgeCredit,ite_eq_left joint] using least

theorem forest_credit_sum (xs : Blocks) :
    (∑ j : Fin (bases xs).length, incoming xs j.val) = forestCredit xs := by
  have indexed : List.ofFn (fun j : Fin (bases xs).length => j.val) = List.range (bases xs).length := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  unfold forestCredit
  rw [← indexed,List.map_ofFn,List.sum_ofFn]
  rfl

theorem normalized_forest_cover {m : Nat} {bs : Blocks} (ok : recognizesForest m bs = true) (z : Word m) :
    z ∈ choices m (normalized m bs) ↔ z ∈ span m (bases (normalized m bs)).flatten := by
  apply normalized_cover_using z
  dsimp only
  intro allowed sizes localCard wide inside
  let xs := normalized m bs
  let gs := bases xs
  let R := rankTotal xs
  let weight (k : Fin gs.length) := 2 ^ (R - gs[k.val].length)
  let bonus (k : Fin gs.length) := incoming xs k.val
  have tests := Bool.and_eq_true_iff.mp ok
  refine cover_fibre_forest z inside wide tests.1 allowed weight bonus (2^R)
    (local_scale xs localCard) ?_ ?_
  · intro j
    rcases incoming_spec xs j.val with zero | ⟨pos,earlier,joint,value⟩
    · exact Or.inl zero
    let i : Fin gs.length := ⟨pos,earlier.trans j.isLt⟩
    have diff : i ≠ j := fun e => (Nat.ne_of_lt earlier) (congrArg Fin.val e)
    let W := 2 ^ (R - (gs[i.val].length + gs[j.val].length))
    refine Or.inr ⟨i,earlier,W,joint,local_pair_scale xs localCard i j diff,?_⟩
    rw [localCard i,localCard j,sizes i,sizes j]
    change _ = rebate R (xs.getD pos []).length gs[i.val].length (xs.getD j.val []).length gs[j.val].length
    have eq : incoming xs j.val = rebate R (xs.getD pos []).length (gs.getD pos []).length
        (xs.getD j.val []).length (gs.getD j.val []).length := value
    rw [List.getD_eq_getElem gs [] i.isLt,List.getD_eq_getElem gs [] j.isLt] at eq
    exact eq
  · change (∑ k : Fin gs.length, (Nat.card (LocalSpace m gs k) - (allowed k).card) *
        2^(rankTotal xs-gs[k.val].length)) < 2^R + ∑ k : Fin gs.length, incoming xs k.val
    rw [expense_exact xs allowed sizes localCard,forest_credit_sum]
    exact of_decide_eq_true tests.2

theorem forest_after_union {m : Nat} {bs : Blocks} (ok : recognizes m bs = true) :
    recognizesForest m bs = true := by
  have checks := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨checks.1,?_⟩
  apply decide_eq_true
  exact (of_decide_eq_true checks.2).trans_le (Nat.le_add_right _ _)

theorem forest_after_overlap {m : Nat} {bs : Blocks} (ok : recognizesOverlap m bs = true) :
    recognizesForest m bs = true := by
  let xs := normalized m bs
  let gs := bases xs
  have checks := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨i,j⟩,listed,found⟩ := List.any_eq_true.mp checks.2
  have part := Bool.and_eq_true_iff.mp found
  have edges := Bool.and_eq_true_iff.mp part.1
  have spanCredit : credit xs (i,j) ≤ forestCredit xs :=
    (edge_le_incoming (of_decide_eq_true edges.1) edges.2).trans
      (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_range.mpr (RePair.candidate_iff.mp listed).2)))
  apply Bool.and_eq_true_iff.mpr
  refine ⟨checks.1,?_⟩
  apply decide_eq_true
  exact (of_decide_eq_true part.2).trans_le (Nat.add_le_add_left spanCredit _)

theorem joint_forest_cover {m : Nat} {bs : Blocks} (ok : recognizesForest m bs = true) (z : Word m) :
    z ∈ choices m bs ↔ z + (bs.map (ofList m ∘ DensePair.anchor)).sum ∈
      span m (bases (normalized m bs)).flatten :=
  (shift_choices m bs z).trans (normalized_forest_cover ok _)

def askForest (q : Instance) : Option Bool :=
  if recognizesForest q.1.length q.2 then some (checkSpan q) else none

theorem askForest_exact {q : Instance} {b : Bool} (hit : askForest q = some b) :
    b = true ↔ RePair.HasSum q := by
  unfold askForest at hit
  split at hit
  · rename_i cleared
    cases hit
    change _ ↔ ofList q.1.length q.1 ∈ choices q.1.length q.2
    unfold checkSpan
    rw [inSpan_exact,length_listXor,xor_read,List.map_cons,List.sum_cons,List.map_map]
    exact (joint_forest_cover cleared _).symm
  · contradiction

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
