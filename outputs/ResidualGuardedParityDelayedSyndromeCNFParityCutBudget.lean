import ResidualGuardedParityDelayedSyndromeCNFParityCutPlan
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionXorBudget

/-! Account for the bit cost of all orders on the finite numerical vocabulary. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

open Cslib.Logic.PL NAEProjection Turing.MultiTapeTM

abbrev encKey (m : Nat) := encXorFin (numericFormula m).length

private theorem nat_bits (v : Nat) : (encNat v).length ≤ v+1 := by
  rw [encNat_apply,Nat.size_eq_bits_len,Nat.size_le]
  exact (Nat.lt_succ_self v).trans Nat.lt_two_pow_self

private theorem name_bits {m v : Nat} (small : v < m+m^2) :
    (encNat v).length ≤ (m+1)^2+1 := by
  have bound : m+m^2 ≤ (m+1)^2 := by nlinarith
  exact (nat_bits v).trans (by omega)

private theorem order_bits (m : Nat) (order : List Nat) (unique : order.Nodup)
    (alphabet : ∀ v ∈ order, v < m+m^2) :
    (encList encNat order).length ≤ (m+1)^2*(2*(m+1)^2+3) := by
  have sub : order.toFinset ⊆ Finset.range (m+m^2) := by
    intro v used
    exact Finset.mem_range.mpr (alphabet v (List.mem_toFinset.mp used))
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup unique,Finset.card_range] at count
  have square : m+m^2 ≤ (m+1)^2 := by nlinarith
  have bits := length_encList_le encNat order (fun v used => name_bits (alphabet v used))
  exact bits.trans (by
    rw [show 2*((m+1)^2+1)+1 = 2*(m+1)^2+3 by omega]
    exact Nat.mul_le_mul_right _ (count.trans square))

private theorem row_bits (m : Nat) (r : Clause Nat) (used : r ∈ numericFormula m) :
    (BatchBinary.encRow r).length ≤ 12*(m+1)^2+27 := by
  have each (l : Literal Nat) (seen : l ∈ r) : (BatchBinary.encLit l).length ≤ 2*(m+1)^2+4 := by
    have small := name_bits (numeric_vars_bound (CNF.mem_vars.mpr ⟨r,used,l.2,seen⟩))
    simp only [BatchBinary.encLit,length_encPair,encBool_apply,List.length_singleton]
    omega
  have len := length_encList_le BatchBinary.encLit r each
  rw [numeric_width m r used] at len
  exact len.trans (by omega)

private theorem jobs_bits (m : Nat) (order : List Nat) :
    (encList (encClauseJob (encKey m)) (numericPlan m order).listed.2.2).length ≤
      4*(m+1)^2*(40*(m+1)^2+61) := by
  let p := numericPlan m order
  have formulaCount := numeric_clause_bound m
  have uniformCount : (numericFormula m).length ≤ 4*(m+1)^2 :=
    formulaCount.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) 2))
  have count : p.listed.2.2.length ≤ 4*(m+1)^2 := by
    have size : p.listed.2.2.length = (numericFormula m).length := by
      simp only [p,PlanProblem.listed,numericPlan,List.length_map,List.length_finRange]
    rw [size]
    exact uniformCount
  have each (job : ClauseJob (ClauseIndex m)) (used : job ∈ p.listed.2.2) :
      (encClauseJob (encKey m) job).length ≤ 20*(m+1)^2+30 := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp used
    have name : (encKey m k).length ≤ 4*(m+1)^2+1 := by
      change (encNat k.val).length ≤ _
      have small := k.isLt
      exact (nat_bits k.val).trans (by omega)
    have row : (BatchBinary.encRow (p.rows k)).length ≤ 12*(m+1)^2+27 :=
      row_bits m _ (List.mem_of_getElem rfl)
    change (encPair (encKey m) BatchBinary.encRow (k,p.rows k)).length ≤ _
    rw [length_encPair]
    change 2*(encKey m k).length + 1 + (BatchBinary.encRow (p.rows k)).length ≤ _
    omega
  have length := length_encList_le (encClauseJob (encKey m)) p.listed.2.2 each
  exact length.trans (by
    rw [show 2*(20*(m+1)^2+30)+1 = 40*(m+1)^2+61 by omega]
    exact Nat.mul_le_mul_right _ count)

theorem numeric_listed_input_bits (m : Nat) (order : List Nat) (unique : order.Nodup)
    (alphabet : ∀ v ∈ order, v < m+m^2) :
    (encListedProblem (encXorFin 0) (encKey m) (numericPlan m order).listed).length ≤ 1024*(m+1)^4 := by
  have names := order_bits m order unique alphabet
  have jobs := jobs_bits m order
  change (encPair (encList encNat) (encPair (encList (encPairJob (encXorFin 0)))
    (encList (encClauseJob (encKey m)))) (order,[],(numericPlan m order).listed.2.2)).length ≤ _
  simp only [length_encPair,encList_nil,List.length_nil,Nat.mul_zero,Nat.zero_add]
  let E := (m+1)^2
  rw [show (m+1)^4 = E^2 from pow_mul (m+1) 2 2]
  change _ ≤ E*(2*E+3) at names
  change _ ≤ 4*E*(40*E+61) at jobs
  have square : 1 ≤ E := Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.zero_le m)) 2
  have growth : E ≤ E*E := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left E square
  nlinarith

open Filter in
theorem numeric_each_fixed_degree_eventually_unknown (degree : Nat) :
    ∀ᶠ n : Nat in atTop, ∀ order : List Nat,
      order.Nodup → (∀ v : Fin (2*n), v.val ∈ order) → (∀ v ∈ order, v < 2*n+(2*n)^2) →
      decidePrunedListedPoly (encXorFin 0) (encKey (2*n)) degree (numericPlan (2*n) order).listed = none := by
  filter_upwards [polynomial_below_two_pow (16385^degree) (4*degree)] with n eventually
  intro order unique cover alphabet
  apply numeric_capped_unknown unique cover
  have size := numeric_listed_input_bits (2*n) order unique alphabet
  have power := Nat.pow_le_pow_left (by omega : 2*n+1 ≤ 2*(n+1)) 4
  rw [mul_pow] at power
  have sixteen : (2*n+1)^4 ≤ 16*(n+1)^4 := power
  have pos : 0 < (n+1)^4 := by positivity
  have bound : (encListedProblem (encXorFin 0) (encKey (2*n)) (numericPlan (2*n) order).listed).length+1
      ≤ 16385*(n+1)^4 := by omega
  have budget := Nat.pow_le_pow_left bound degree
  rw [mul_pow,← pow_mul] at budget
  exact budget.trans_lt eventually

private theorem terminal_of_row {m : Nat} {u v : Fin m} (ordered : u < v) (i : Fin m)
    (side : i = u ∨ i = v) : i.val ∈ (numericFormula m).vars := by
  let e : Edge m := ⟨(u,v),ordered⟩
  let row : Clause (Wire m) := [(.inl u,true),(.inl v,true),(.inr e,false)]
  have listed : row ∈ formula m := by
    apply List.mem_flatMap.mpr
    refine ⟨u,List.mem_finRange u,List.mem_flatMap.mpr ⟨v,List.mem_finRange v,?_⟩⟩
    simp [rowsBetween,ordered,PolarityProjection.xorRows,e,row]
  have lit : (Sum.inl i,true) ∈ row := by rcases side with rfl | rfl <;> simp [row]
  apply CNF.mem_vars.mpr
  exact ⟨encodeClause row,List.mem_map_of_mem listed,true,List.mem_map_of_mem lit⟩

theorem terminals_occur {m : Nat} (two : 2 ≤ m) (i : Fin m) : i.val ∈ (numericFormula m).vars := by
  let j : Fin m := ⟨0,by omega⟩
  by_cases lt : j < i
  · exact terminal_of_row lt i (.inr rfl)
  · let k : Fin m := ⟨1,by omega⟩
    have next : i < k := by
      change ¬0 < i.val at lt
      change i.val < 1
      omega
    exact terminal_of_row next i (.inl rfl)

open Filter in
theorem numeric_each_fixed_degree_every_permutation_unknown (degree : Nat) :
    ∀ᶠ n : Nat in atTop, ∀ order : List Nat,
      (numericFormula (2*n)).vars.dedup.Perm order →
      decidePrunedListedPoly (encXorFin 0) (encKey (2*n)) degree (numericPlan (2*n) order).listed = none := by
  filter_upwards [numeric_each_fixed_degree_eventually_unknown degree,eventually_ge_atTop 1] with n failure positive
  intro order perm
  apply failure order (perm.nodup_iff.mp (List.nodup_dedup _))
  · intro v
    exact perm.mem_iff.mp (List.mem_dedup.mpr (terminals_occur (by omega) v))
  · intro v used
    exact numeric_vars_bound (List.mem_dedup.mp (perm.mem_iff.mpr used))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.numeric_each_fixed_degree_every_permutation_unknown
