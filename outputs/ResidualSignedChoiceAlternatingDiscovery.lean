import ResidualSignedChoiceAlternating
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! Bounded forward scans recover canonical representatives from a permutation. -/
namespace CanonicalResidual.SignedChoice.Alternating

open Equiv Equiv.Perm
open Cslib.Logic.PL

def trace {α : Type*} (next : α → α) : Nat → α → List α
  | 0, _ => []
  | n+1, start => start :: trace next n (next start)

theorem trace_length {α : Type*} (next : α → α) (n : Nat) (start : α) :
    (trace next n start).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih => simp [trace,ih]

theorem trace_membership {α : Type*} (next : Perm α) (n : Nat) (start v : α) :
    v ∈ trace next n start ↔ ∃ i < n, (next ^ i) start = v := by
  induction n generalizing start with
  | zero => simp [trace]
  | succ k ih =>
    rw [trace,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨i,hi,hit⟩)
      · exact ⟨0,Nat.zero_lt_succ _,by simp⟩
      · exact ⟨i+1,Nat.succ_lt_succ hi,by simpa [pow_succ,mul_apply] using hit⟩
    · rintro ⟨_ | i,below,hit⟩
      · exact Or.inl (by simpa using hit.symm)
      · exact Or.inr ⟨i,Nat.lt_of_succ_lt_succ below,by simpa [pow_succ,mul_apply] using hit⟩

theorem trace_covers {α : Type*} [Fintype α] (next : Perm α) (start v : α) :
    v ∈ trace next (Fintype.card α) start ↔ next.SameCycle start v := by
  classical
  rw [trace_membership]
  constructor
  · rintro ⟨i,_,hit⟩
    exact ⟨i,by simpa using hit⟩
  · intro orbit
    by_cases fixed : next start = start
    · have same : v = start := by
        obtain ⟨i,hit⟩ := orbit.exists_nat_pow_eq
        have constant (j : Nat) : (next ^ j) start = start := by
          induction j with
          | zero => simp
          | succ k ih => simpa [pow_succ,mul_apply,fixed] using ih
        exact hit.symm.trans (constant i)
      exact ⟨0,Fintype.card_pos_iff.mpr ⟨start⟩,by simpa using same.symm⟩
    · let localCycle := next.cycleOf start
      have localCyclic : localCycle.IsCycle := isCycle_cycleOf next fixed
      obtain ⟨i,hit⟩ := orbit.exists_nat_pow_eq
      have period : 0 < orderOf localCycle := orderOf_pos localCycle
      have card : orderOf localCycle ≤ Fintype.card α := by
        rw [localCyclic.orderOf]
        exact Finset.card_le_univ _
      refine ⟨i % orderOf localCycle,(Nat.mod_lt _ period).trans_le card,?_⟩
      rw [pow_mod_orderOf_cycleOf_apply]
      exact hit

private theorem power_path {α : Type*} (next : Perm α) (start : α) (i : Nat) :
    Relation.ReflTransGen (fun u w => next u = w) start ((next ^ i) start) := by
  induction i with
  | zero => simpa using (Relation.ReflTransGen.refl (r := fun u w => next u = w) (a := start))
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.tail rfl

def representative {α : Type*} [LinearOrder α] (next : α → α) (fuel : Nat) (start : α) : α :=
  (trace next fuel start).min?.getD start

theorem representative_spec {α : Type*} [LinearOrder α] (next : α → α) {fuel : Nat}
    (positive : 0 < fuel) (start : α) :
    representative next fuel start ∈ trace next fuel start ∧
      ∀ v ∈ trace next fuel start, representative next fuel start ≤ v := by
  have nonempty : trace next fuel start ≠ [] := by
    intro empty
    have length := trace_length next fuel start
    rw [empty,List.length_nil] at length
    exact positive.ne' length.symm
  cases found : (trace next fuel start).min? with
  | none => exact (nonempty (List.min?_eq_none_iff.mp found)).elim
  | some point =>
    simpa [representative,found] using (List.min?_eq_some_iff.mp found)

def discoverOrbits {α : Type*} [Fintype α] [LinearOrder α] (next : Perm α) : Orbits next where
  rep := representative next (Fintype.card α)
  stable v := by
    have same : ∀ u, u ∈ trace next (Fintype.card α) (next v) ↔ u ∈ trace next (Fintype.card α) v :=
      fun u => (trace_covers next (next v) u).trans (sameCycle_apply_left.trans (trace_covers next v u).symm)
    have positive : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨v⟩
    have left := representative_spec next positive (next v)
    have right := representative_spec next positive v
    exact le_antisymm (left.2 _ ((same _).mpr right.1)) (right.2 _ ((same _).mp left.1))
  reaches v := by
    have positive : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨v⟩
    have selected := (representative_spec next positive v).1
    obtain ⟨i,_,hit⟩ := (trace_membership next _ v _).mp selected
    exact hit ▸ power_path next v i

variable {α ρ : Type*}

def findOwner [DecidableEq ρ] (row : α → ρ) (target : ρ) : List α → Option α × Nat
  | [] => (none,0)
  | v :: tail =>
    if row v = target then (some v,1) else
      let result := findOwner row target tail
      (result.1,result.2 + 1)

theorem findOwner_count [DecidableEq ρ] (row : α → ρ) (target : ρ) (names : List α) :
    (findOwner row target names).2 ≤ names.length := by
  induction names with
  | nil => simp [findOwner]
  | cons _ _ ih => simp [findOwner]; split <;> simp_all

theorem findOwner_exact [DecidableEq ρ] {row : α → ρ} (distinct : Function.Injective row)
    {v : α} {names : List α} (listed : v ∈ names) :
    (findOwner row (row v) names).1 = some v := by
  induction names with
  | nil => simp at listed
  | cons w tail ih =>
    by_cases eq : w = v
    · subst w
      simp [findOwner]
    · have different : row w ≠ row v := fun same => eq (distinct same)
      exact by simpa [findOwner,different] using ih (List.mem_cons.mp listed |>.resolve_left (Ne.symm eq))

def discoverPermutation [DecidableEq ρ] (names : List α) (all : ∀ v, v ∈ names)
    (first second : α → ρ) (left : Function.Injective first) (right : Function.Injective second)
    (range : Set.range first = Set.range second) : Perm α := by
  let forward (v : α) := (findOwner first (second v) names).1.getD v
  let backward (v : α) := (findOwner second (first v) names).1.getD v
  have align (v : α) : first (forward v) = second v := by
    obtain ⟨w,hit⟩ := range ▸ (Set.mem_range_self v : second v ∈ Set.range second)
    simp only [forward,← hit,findOwner_exact left (all w),Option.getD_some]
  have unalign (v : α) : second (backward v) = first v := by
    obtain ⟨w,hit⟩ := range ▸ (Set.mem_range_self v : first v ∈ Set.range first)
    simp only [backward,← hit,findOwner_exact right (all w),Option.getD_some]
  exact ⟨forward,backward,fun v => right ((unalign _).trans (align v)),
    fun v => left ((align _).trans (unalign v))⟩

theorem discoverPermutation_exact [DecidableEq ρ] (names : List α) (all : ∀ v, v ∈ names)
    (first second : α → ρ) (left : Function.Injective first) (right : Function.Injective second)
    (range : Set.range first = Set.range second) (v : α) :
    first (discoverPermutation names all first second left right range v) = second v := by
  obtain ⟨w,hit⟩ := range ▸ (Set.mem_range_self v : second v ∈ Set.range second)
  change first ((findOwner first (second v) names).1.getD v) = second v
  simp only [← hit,findOwner_exact left (all w),Option.getD_some]

def countedTrace (step : α → α × Nat) : Nat → α → List α × Nat
  | 0, _ => ([],0)
  | n+1, v =>
    let move := step v
    let after := countedTrace step n move.1
    (v :: after.1,move.2 + after.2)

theorem countedTrace_exact (step : α → α × Nat) (n : Nat) (v : α) :
    (countedTrace step n v).1 = trace (fun w => (step w).1) n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [countedTrace,trace,ih]

theorem countedTrace_bound (step : α → α × Nat) (cap : Nat) (bounded : ∀ w, (step w).2 ≤ cap)
    (n : Nat) (v : α) : (countedTrace step n v).2 ≤ n*cap := by
  induction n generalizing v with
  | zero => simp [countedTrace]
  | succ n ih =>
    simpa [countedTrace,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (bounded v) (ih (step v).1)

def countedRepresentative [LinearOrder α] (step : α → α × Nat) (fuel : Nat) (v : α) : α × Nat :=
  let searched := countedTrace step fuel v
  (searched.1.min?.getD v,searched.2 + fuel)

theorem countedRepresentative_exact [LinearOrder α] (step : α → α × Nat) (fuel : Nat) (v : α) :
    (countedRepresentative step fuel v).1 = representative (fun w => (step w).1) fuel v := by
  simp [countedRepresentative,countedTrace_exact,representative]

theorem countedRepresentative_bound [LinearOrder α] (step : α → α × Nat) (cap : Nat)
    (bounded : ∀ w, (step w).2 ≤ cap) (n : Nat) (v : α) :
    (countedRepresentative step n v).2 ≤ n*cap+n :=
  Nat.add_le_add_right (countedTrace_bound step cap bounded n v) n

theorem supplied_pair_bound [Fintype α] [DecidableEq ρ] [LinearOrder α] (names : List α)
    (all : ∀ v, v ∈ names) (first second : α → ρ) (left : Function.Injective first)
    (right : Function.Injective second) (range : Set.range first = Set.range second) (v : α) :
    let move (w : α) := let hit := findOwner first (second w) names; (hit.1.getD w,hit.2)
    let result := countedRepresentative move (Fintype.card α) v
    result.1 = (discoverOrbits (discoverPermutation names all first second left right range)).rep v ∧
      result.2 ≤ Fintype.card α * (names.length + 1) := by
  dsimp only
  constructor
  · exact countedRepresentative_exact _ _ _
  · rw [Nat.mul_add,Nat.mul_one]
    exact countedRepresentative_bound _ names.length (fun w => findOwner_count first (second w) names) _ v

def countedCycleClause {β : Type*} (rep : α → β × Nat) (low high : α → Bool) :
    Clause α → Option (Clause β) × Nat
  | [] => (some [],0)
  | (v,b) :: tail =>
    if low v = high v then
      if low v = b then (none,2) else
        let rest := countedCycleClause rep low high tail
        (rest.1,rest.2+2)
    else
      let rest := countedCycleClause rep low high tail
      let hit := rep v
      (rest.1.map (fun r => (hit.1,high v == b) :: r),rest.2+hit.2+2)

theorem countedCycleClause_exact {β : Type*} (rep : α → β × Nat) (low high : α → Bool) (r : Clause α) :
    (countedCycleClause rep low high r).1 = cycleClause (fun v => (rep v).1) low high r := by
  induction r with
  | nil => rfl
  | cons l tail ih =>
    obtain ⟨v,b⟩ := l
    by_cases same : low v = high v
    · by_cases truth : low v = b
      · simp only [countedCycleClause,cycleClause,ite_eq_left same,ite_eq_left truth]
      · simpa only [countedCycleClause,cycleClause,ite_eq_left same,ite_eq_right truth] using ih
    · simp only [countedCycleClause,cycleClause,ite_eq_right same,ih]

theorem countedCycleClause_bound {β : Type*} (rep : α → β × Nat) (low high : α → Bool)
    (cap : Nat) (bounded : ∀ v, (rep v).2 ≤ cap) (r : Clause α) :
    (countedCycleClause rep low high r).2 ≤ r.length*(cap+2) := by
  induction r with
  | nil => simp [countedCycleClause]
  | cons l tail ih =>
    obtain ⟨v,b⟩ := l
    have localBound := bounded v
    simp only [List.length_cons,Nat.succ_mul]
    by_cases same : low v = high v
    · by_cases truth : low v = b
      · simp only [countedCycleClause,ite_eq_left same,ite_eq_left truth]; omega
      · simp only [countedCycleClause,ite_eq_left same,ite_eq_right truth]; omega
    · simp only [countedCycleClause,ite_eq_right same]; omega

def countedCycleFormula {β : Type*} (rep : α → β × Nat) (low high : α → Bool)
    (rows : ρ → Clause α) (subsumed : ρ → Bool × Nat) : List ρ → CNF β × Nat
  | [] => ([],0)
  | r :: tail =>
    let checked := subsumed r
    let rest := countedCycleFormula rep low high rows subsumed tail
    if checked.1 then (rest.1,rest.2+checked.2+1) else
      let row := countedCycleClause rep low high (rows r)
      (row.1.toList ++ rest.1,rest.2+checked.2+row.2+1)

theorem countedCycleFormula_exact {β : Type*} (rep : α → β × Nat) (low high : α → Bool)
    (rows : ρ → Clause α) (subsumed : ρ → Bool × Nat) (indices : List ρ) :
    (countedCycleFormula rep low high rows subsumed indices).1 = cycleFormula (fun v => (rep v).1) low high
      ((indices.filter (fun r => !(subsumed r).1)).map rows) := by
  induction indices with
  | nil => rfl
  | cons r tail ih =>
    cases selected : (subsumed r).1 <;>
      cases compiled : cycleClause (fun v => (rep v).1) low high (rows r) <;>
      simp [countedCycleFormula,cycleFormula,selected,ih,countedCycleClause_exact,compiled]

theorem countedCycleFormula_bound {β : Type*} (rep : α → β × Nat) (low high : α → Bool)
    (rows : ρ → Clause α) (subsumed : ρ → Bool × Nat) (indices : List ρ)
    (cap lookup : Nat) (reps : ∀ v, (rep v).2 ≤ cap) (checks : ∀ r, (subsumed r).2 ≤ lookup) :
    (countedCycleFormula rep low high rows subsumed indices).2 ≤
      indices.length*(lookup+1) + ((indices.map (fun r => (rows r).length)).sum)*(cap+2) := by
  induction indices with
  | nil => simp [countedCycleFormula]
  | cons r tail ih =>
    have bound := checks r
    have row := countedCycleClause_bound rep low high cap reps (rows r)
    cases selected : (subsumed r).1 <;>
      simp [countedCycleFormula,selected,Nat.succ_mul,Nat.add_mul] <;> omega

theorem findOwner_sound [DecidableEq ρ] (row : α → ρ) (target : ρ) (names : List α) :
    (findOwner row target names).1.isSome = true → target ∈ Set.range row := by
  induction names with
  | nil => simp [findOwner]
  | cons v tail ih =>
    by_cases hit : row v = target
    · exact fun _ => ⟨v,hit⟩
    · simpa [findOwner,hit] using ih

def compilePair [Fintype α] [LinearOrder α] [DecidableEq ρ] (names : List α)
    (first second : α → ρ) (low high : α → Bool) (rows : ρ → Clause α) (indices : List ρ) : CNF α × Nat :=
  let move (v : α) := let hit := findOwner first (second v) names; (hit.1.getD v,hit.2)
  let covered (r : ρ) := let hit := findOwner first r names; (hit.1.isSome,hit.2)
  countedCycleFormula (countedRepresentative move (Fintype.card α)) low high rows covered indices

theorem compilePair_bound [Fintype α] [LinearOrder α] [DecidableEq ρ] (names : List α)
    (first second : α → ρ) (low high : α → Bool) (rows : ρ → Clause α) (indices : List ρ) :
    (compilePair names first second low high rows indices).2 ≤
      indices.length*(names.length+1) +
        ((indices.map (fun r => (rows r).length)).sum)*(Fintype.card α*(names.length+1)+2) := by
  unfold compilePair
  apply countedCycleFormula_bound
  · intro v
    rw [Nat.mul_add,Nat.mul_one]
    exact countedRepresentative_bound _ names.length (fun w => findOwner_count first (second w) names) _ v
  · exact fun r => findOwner_count first r names

theorem compilePair_exact [Fintype α] [LinearOrder α] [DecidableEq ρ] (names : List α) (all : ∀ v, v ∈ names)
    (first second : α → ρ) (left : Function.Injective first) (right : Function.Injective second)
    (range : Set.range first = Set.range second) (rows : ρ → Clause α) (indices : List ρ)
    (low high : α → Bool) (lowOffered : ∀ v, (v,low v) ∈ rows (first v))
    (highOffered : ∀ v, (v,high v) ∈ rows (second v)) :
    let next := discoverPermutation names all first second left right range
    (compilePair names first second low high rows indices).1.Satisfiable ↔
      ∃ orient : α → Bool, Function.Injective (chosenRow first next orient) ∧
        CNF.eval (chosenValue low high orient) (indices.map rows) = true := by
  let next := discoverPermutation names all first second left right range
  let used (r : ρ) := (findOwner first r names).1.isSome
  have scope (r : ρ) : used r = true ↔ r ∈ Set.range first := by
    refine ⟨findOwner_sound first r names,?_⟩
    rintro ⟨v,rfl⟩
    simp [used,findOwner_exact left (all v)]
  have same : ∀ v, first (next v) = second v := discoverPermutation_exact names all first second left right range
  have highOK (v : α) : (v,high v) ∈ rows (first (next v)) := same v ▸ highOffered v
  have reps : (fun v => (countedRepresentative
      (fun w => let hit := findOwner first (second w) names; (hit.1.getD w,hit.2)) (Fintype.card α) v).1) =
      (discoverOrbits next).rep := by
    funext v
    exact (supplied_pair_bound names all first second left right range v).1
  dsimp only
  rw [compilePair,countedCycleFormula_exact,reps]
  exact matched_cycle_iff left (discoverOrbits next) rows indices used scope low high lowOffered highOK

end CanonicalResidual.SignedChoice.Alternating
