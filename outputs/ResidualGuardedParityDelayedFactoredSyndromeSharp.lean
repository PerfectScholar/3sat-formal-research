import ResidualGuardedParityDelayedAffineViewExample

/-! Even completely local guard rows can saturate a single global signature table. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open Cofactor (Assignment)
open OrderLower (leftName rightName word)
open AffineRows (Equations)
open AffineView (sources sources_exact sources_valid)

def localGuards (n : Nat) : Equations :=
  (List.finRange n).map fun i => ⟨[leftName i,rightName i],false⟩

theorem localGuards_length (n : Nat) : (localGuards n).length = n := by
  simp [localGuards]

theorem all_local_signatures (n : Nat) (s : Bits) (size : s.length = n) :
    s ∈ table (localGuards n) (sources n ++ [free (localGuards n) (sources n)]) := by
  rw [completed_exact _ _ (sources_valid n)]
  let a := word (fun (_ : Fin n) => true) (fun i => !s[i.val]?.getD false)
  refine ⟨a,(sources_exact _ _).mpr (fun i => by simp [a]),?_⟩
  apply List.ext_getElem
  · simp [localGuards_length,size]
  · intro i left right
    have below : i < n := by simpa [localGuards_length] using left
    simp only [localGuards,List.map_map,List.getElem_map,List.getElem_finRange,Function.comp_apply]
    change (([leftName ⟨i,below⟩,rightName ⟨i,below⟩].map a).sum) = s[i]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,a,OrderLower.word_left,
      OrderLower.word_right,List.getElem?_eq_getElem right,Option.getD_some]
    cases s[i] <;> decide

theorem table_sharp (n : Nat) :
    (table (localGuards n) (sources n ++ [free (localGuards n) (sources n)])).length = 2^n := by
  apply Nat.le_antisymm
  · simpa only [localGuards_length] using acceptsRows_table_bound (localGuards n) (sources n) (sources_valid n)
  · rw [← words_length]
    exact List.Nodup.length_le_of_subset (words_nodup n)
      (fun s hs => all_local_signatures n s ((words_exact n s).mp hs))

theorem localGuards_discharge (n : Nat) : sharedRows (localGuards n) (sources n) = [] := by
  apply sharedRows_empty
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  refine ⟨orFactor (leftName i) (rightName i),List.mem_map_of_mem (List.mem_finRange i),?_⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl <;> simp [orFactor,suffixUnion,support,singleton]

theorem localized_table_bound (n : Nat) :
    let G := sharedRows (localGuards n) (sources n)
    let fs := localize (localGuards n) (sources n)
    (table G (fs ++ [free G fs])).length ≤ 1 := by
  dsimp only
  rw [localGuards_discharge n]
  exact acceptsRows_table_bound [] _ (localize_valid _ _ (sources_valid n))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.table_sharp
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.localized_table_bound
