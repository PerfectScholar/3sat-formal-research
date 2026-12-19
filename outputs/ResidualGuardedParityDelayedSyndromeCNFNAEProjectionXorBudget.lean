import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionXorAntichain
import Mathlib.Analysis.SpecificLimits.Normed

/-! Compare the crossed-order antichain to fixed-degree caps on the actual binary input. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cslib.Logic.PL Turing.MultiTapeTM

def encXorFin (n : Nat) : Fin n ↪ List Bool :=
  (⟨Fin.val,Fin.val_injective⟩ : Fin n ↪ Nat).trans encNat

abbrev encXorIndex (n : Nat) := encPair (encXorFin n) encBool

private theorem name_bits {n v : Nat} (bound : v ≤ 2*n) : (encNat v).length ≤ 2*n+1 := by
  rw [encNat_apply,Nat.size_eq_bits_len,Nat.size_le]
  exact lt_trans (by omega : v < 2*n+1) Nat.lt_two_pow_self

private theorem names_bits (n : Nat) :
    (encList encNat (disjointXorProblem n).names).length ≤ (2*n)*(4*n+3) := by
  have count : (disjointXorProblem n).names.length = 2*n := by
    simp [disjointXorProblem]
    omega
  have each (v : Nat) (used : v ∈ (disjointXorProblem n).names) : (encNat v).length ≤ 2*n+1 := by
    apply name_bits
    rcases List.mem_append.mp used with first | last
    · have h := List.mem_range.mp first
      omega
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp last
      have h := List.mem_range.mp hi
      omega
  have bits := length_encList_le encNat (disjointXorProblem n).names each
  rw [count] at bits
  simpa only [show 2*(2*n+1)+1 = 4*n+3 by omega] using bits

private theorem key_bits {n : Nat} (key : XorIndex n) : (encXorIndex n key).length ≤ 4*n+4 := by
  have small := key.1.isLt
  have name := name_bits (n := n) (v := key.1.val) (by omega)
  change (encPair encNat encBool (key.1.val,key.2)).length ≤ 4*n+4
  simp only [length_encPair,encBool_apply,List.length_singleton]
  omega

private theorem row_bits {n : Nat} (key : XorIndex n) :
    (BatchBinary.encRow ((disjointXorProblem n).rows key)).length ≤ 16*n+18 := by
  have small := key.1.isLt
  have each (lit : Literal Nat) (used : lit ∈ (disjointXorProblem n).rows key) :
      (BatchBinary.encLit lit).length ≤ 4*n+4 := by
    have number : lit.1 ≤ 2*n := by
      rcases List.mem_cons.mp used with first | last
      · rw [first]
        dsimp only
        omega
      · have shape : lit = (n+key.1.val,key.2) := List.mem_singleton.mp last
        rw [shape]
        dsimp only
        omega
    have head := name_bits number
    simp only [BatchBinary.encLit,length_encPair,encBool_apply,List.length_singleton]
    omega
  have bits := length_encList_le BatchBinary.encLit ((disjointXorProblem n).rows key) each
  change (BatchBinary.encRow ((disjointXorProblem n).rows key)).length ≤ 2*(2*(4*n+4)+1) at bits
  exact bits.trans (by omega)

private theorem rows_count (n : Nat) : (disjointXorProblem n).clauses.length = 2*n := by
  have lengths (indices : List (Fin n)) :
      (indices.flatMap (fun i => [(i,false),(i,true)])).length = 2*indices.length := by
    induction indices with
    | nil => rfl
    | cons i tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  simpa only [disjointXorProblem,List.length_finRange] using lengths (List.finRange n)

private theorem encoded_rows_bits (n : Nat) :
    (encList (encClauseJob (encXorIndex n)) (disjointXorProblem n).listed.2.2).length ≤
      (2*n)*(48*n+55) := by
  have length : (disjointXorProblem n).listed.2.2.length = 2*n := by
    simpa only [PlanProblem.listed,List.length_map] using rows_count n
  have each (job : ClauseJob (XorIndex n)) (used : job ∈ (disjointXorProblem n).listed.2.2) :
      (encClauseJob (encXorIndex n) job).length ≤ 24*n+27 := by
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp used
    have tag := key_bits key
    have row := row_bits key
    change (encPair (encXorIndex n) BatchBinary.encRow (key,(disjointXorProblem n).rows key)).length ≤ 24*n+27
    rw [length_encPair]
    change 2*(encXorIndex n key).length+1+(BatchBinary.encRow ((disjointXorProblem n).rows key)).length ≤ 24*n+27
    omega
  have total := length_encList_le (encClauseJob (encXorIndex n)) (disjointXorProblem n).listed.2.2 each
  rw [length] at total
  simpa only [show 2*(24*n+27)+1 = 48*n+55 by omega] using total

theorem xor_listed_input_bits (n : Nat) :
    (encListedProblem (encXorFin 0) (encXorIndex n) (disjointXorProblem n).listed).length ≤ 256*(n+1)^2 := by
  have names := names_bits n
  have rows := encoded_rows_bits n
  change (encPair (encList encNat) (encPair (encList (encPairJob (encXorFin 0)))
    (encList (encClauseJob (encXorIndex n))))
      ((disjointXorProblem n).names,[],(disjointXorProblem n).listed.2.2)).length ≤ _
  simp only [length_encPair,encList_nil,List.length_nil,Nat.mul_zero,Nat.zero_add]
  nlinarith

open Filter Topology in
theorem polynomial_below_two_pow (coefficient degree : Nat) :
    ∀ᶠ n : Nat in atTop, coefficient*(n+1)^degree < 2^n := by
  let factor := coefficient * 2^degree
  have lim := tendsto_pow_const_div_const_pow_of_one_lt degree (r := 2) (by norm_num)
  have multiplied : Tendsto (fun n : Nat => (factor : ℝ) * ((n : ℝ)^degree / 2^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using lim.const_mul (factor : ℝ)
  have under := (tendsto_order.1 multiplied).2 (1 : ℝ) (by norm_num)
  filter_upwards [under,eventually_ge_atTop 1] with n small positive
  have ratio : ((factor : ℝ) * (n : ℝ)^degree) / 2^n < 1 := by
    simpa only [mul_div_assoc] using small
  have grew : factor*n^degree < 2^n := by
    exact_mod_cast (div_lt_one (by positivity : (0 : ℝ) < 2^n)).mp ratio
  calc
    coefficient*(n+1)^degree ≤ coefficient*(2*n)^degree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = factor*n^degree := by simp only [mul_pow,mul_assoc,factor]
    _ < 2^n := grew

open Filter in
theorem xor_each_fixed_degree_eventually_unknown (degree : Nat) :
    ∀ᶠ n : Nat in atTop,
      decidePrunedListedPoly (encXorFin 0) (encXorIndex n) degree (disjointXorProblem n).listed = none := by
  filter_upwards [polynomial_below_two_pow (257^degree) (2*degree)] with n grows
  apply xor_capped_unknown
  have length := xor_listed_input_bits n
  have positive : 0 < (n+1)^2 := by positivity
  have bound : (encListedProblem (encXorFin 0) (encXorIndex n) (disjointXorProblem n).listed).length+1 ≤
      257*(n+1)^2 := by omega
  have budget := Nat.pow_le_pow_left bound degree
  rw [mul_pow,← pow_mul] at budget
  exact budget.trans_lt grows

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.xor_each_fixed_degree_eventually_unknown
