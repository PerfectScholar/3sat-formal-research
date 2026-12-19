import ResidualGuardedParityDelayedSyndromeCNFFreePairGridCapped
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionXorBudget

/-! Account for clause keys and the real variable order in the binary input. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid

open Cslib.Logic.PL NAEProjection Turing.MultiTapeTM

abbrev encGridTag := encPair (encXorFin 3) (encPair encBool encBool)
abbrev encGridKey (n : Nat) := encPair (encXorFin n) encGridTag

theorem grid_clause_count (n : Nat) : (gridProblem n).clauses.length = 12*n := by
  have size : lines.length = 12 := by decide
  have lengths (indices : List (Fin n)) :
      (indices.flatMap (fun i => lines.map (i,·))).length = 12*indices.length := by
    induction indices with
    | nil => rfl
    | cons _ _ ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,size,List.length_cons,ih]
      omega
  simpa only [gridProblem,List.length_finRange] using lengths (List.finRange n)

private theorem nat_bits (v : Nat) : (encNat v).length ≤ v+1 := by
  rw [encNat_apply,Nat.size_eq_bits_len,Nat.size_le]
  exact (Nat.lt_succ_self v).trans Nat.lt_two_pow_self

theorem grid_key_bits {n : Nat} (k : Key n) : (encGridKey n k).length ≤ 2*n+20 := by
  have a := nat_bits k.1.val
  have b := nat_bits k.2.1.val
  have small := k.1.isLt
  have tag := k.2.1.isLt
  rcases k with ⟨i,l,v,p⟩
  change (encNat i.val).length ≤ i.val+1 at a
  change (encNat l.val).length ≤ l.val+1 at b
  change i.val < n at small
  change l.val < 3 at tag
  change (encPair encNat (encPair encNat (encPair encBool encBool))
    (i.val,l.val,v,p)).length ≤ 2*n+20
  simp only [length_encPair,encBool_apply,List.length_singleton]
  omega

private theorem grid_names_lt {n v : Nat} (used : v ∈ (gridProblem n).names) : v < 9*n := by
  rcases List.mem_append.mp used with early | late
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp early
    have bound := i.isLt
    simp only [name,pin,Fin.val_zero,Nat.mul_zero,Nat.add_zero]
    omega
  · exact List.mem_range.mp (List.mem_filter.mp late).1

private theorem grid_names_bits (n : Nat) :
    (encList encNat (gridProblem n).names).length ≤ (10*n)*(18*n+3) := by
  have count : (gridProblem n).names.length ≤ 10*n := by
    simp only [gridProblem,List.length_append,pinNames,List.length_map,List.length_finRange]
    have small : (remaining n).length ≤ 9*n := by
      simpa only [remaining,List.length_range] using List.length_filter_le (fun x => x % 9 != 0) (List.range (9*n))
    omega
  have each (v : Nat) (used : v ∈ (gridProblem n).names) : (encNat v).length ≤ 9*n+1 :=
    (nat_bits v).trans (by have bound := grid_names_lt used; omega)
  exact (length_encList_le encNat (gridProblem n).names each).trans
    (show (gridProblem n).names.length * (2*(9*n+1)+1) ≤ _ from by
      rw [show 2*(9*n+1)+1 = 18*n+3 by omega]
      exact Nat.mul_le_mul_right _ count)

private theorem grid_row_bits {n : Nat} (k : Key n) :
    (BatchBinary.encRow ((gridProblem n).rows k)).length ≤ 108*n+27 := by
  have each (l : Literal Nat) (used : l ∈ (gridProblem n).rows k) :
      (BatchBinary.encLit l).length ≤ 18*n+4 := by
    have bound := grid_names_lt (grid_order_covers n k l used)
    have bits := nat_bits l.1
    rcases l with ⟨v,b⟩
    change (encNat v).length ≤ v+1 at bits
    simp only [BatchBinary.encLit,length_encPair,encBool_apply,List.length_singleton]
    change 2*(encNat v).length+1+1 ≤ 18*n+4
    omega
  have size : ((gridProblem n).rows k).length = 3 := by simp [gridProblem,namedRow,baseRow]
  have bits := length_encList_le BatchBinary.encLit ((gridProblem n).rows k) each
  rw [size] at bits
  exact bits.trans (by omega)

private theorem grid_jobs_bits (n : Nat) :
    (encList (encClauseJob (encGridKey n)) (gridProblem n).listed.2.2).length ≤ (12*n)*(224*n+137) := by
  have count : (gridProblem n).listed.2.2.length = 12*n := by
    simpa only [PlanProblem.listed,List.length_map] using grid_clause_count n
  have each (job : ClauseJob (Key n)) (used : job ∈ (gridProblem n).listed.2.2) :
      (encClauseJob (encGridKey n) job).length ≤ 112*n+68 := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp used
    have key := grid_key_bits k
    have row := grid_row_bits k
    change (encPair (encGridKey n) BatchBinary.encRow (k,(gridProblem n).rows k)).length ≤ _
    rw [length_encPair]
    change 2*(encGridKey n k).length+1+(BatchBinary.encRow ((gridProblem n).rows k)).length ≤ _
    omega
  have bits := length_encList_le (encClauseJob (encGridKey n)) (gridProblem n).listed.2.2 each
  rwa [count,show 2*(112*n+68)+1 = 224*n+137 by omega] at bits

theorem grid_listed_input_bits (n : Nat) :
    (encListedProblem (encXorFin 0) (encGridKey n) (gridProblem n).listed).length ≤ 8192*(n+1)^2 := by
  have names := grid_names_bits n
  have jobs := grid_jobs_bits n
  change (encPair (encList encNat) (encPair (encList (encPairJob (encXorFin 0)))
    (encList (encClauseJob (encGridKey n)))) ((gridProblem n).names,[],(gridProblem n).listed.2.2)).length ≤ _
  simp only [length_encPair,encList_nil,List.length_nil,Nat.mul_zero,Nat.zero_add]
  nlinarith

open Filter in
theorem grid_each_fixed_degree_eventually_unknown (degree : Nat) :
    ∀ᶠ n : Nat in atTop,
      decidePrunedListedPoly (encXorFin 0) (encGridKey n) degree (gridProblem n).listed = none := by
  filter_upwards [polynomial_below_two_pow (8193^degree) (2*degree)] with n grows
  apply grid_capped_unknown
  have size := grid_listed_input_bits n
  have bound : (encListedProblem (encXorFin 0) (encGridKey n) (gridProblem n).listed).length+1 ≤
      8193*(n+1)^2 := by
    have pos : 0 < (n+1)^2 := by positivity
    omega
  have budget := Nat.pow_le_pow_left bound degree
  rw [mul_pow,← pow_mul] at budget
  exact budget.trans_lt grows

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid.grid_each_fixed_degree_eventually_unknown
