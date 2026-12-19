import ResidualLocalBinary

/-! Literal-choice covers of supplied ternary batches, with a checked allocation cap. -/
namespace CanonicalResidual.BatchBinary

open Cslib.Logic.PL

abbrev Pool := List (CNF Nat)

def expand (pool : Pool) (row : Clause Nat) : Pool :=
  pool.flatMap fun branch => row.map fun l => [l] :: branch

def choices (todo : CNF Nat) : Pool := todo.foldl expand [[]]

def Covers (pool : Pool) (todo : CNF Nat) : Prop :=
  ∀ x : Nat → Bool, (∃ branch ∈ pool, CNF.eval x branch = true) ↔ todo.eval x = true

private theorem expand_eval (pool : Pool) (row : Clause Nat) (x : Nat → Bool) :
    (∃ branch ∈ expand pool row, CNF.eval x branch = true) ↔
      row.eval x = true ∧ (∃ branch ∈ pool, CNF.eval x branch = true) := by
  constructor
  · rintro ⟨branch,used,yes⟩
    obtain ⟨old,known,selected⟩ := List.mem_flatMap.mp used
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp selected
    have split : Literal.eval x l = true ∧ CNF.eval x old = true := by
      simpa [CNF.eval_cons,Clause.eval_cons] using yes
    exact ⟨(Clause.eval_eq_true_iff _ _).mpr ⟨l,inside,by simpa using split.1⟩,old,known,split.2⟩
  · rintro ⟨yes,old,known,model⟩
    obtain ⟨l,inside,hit⟩ := (Clause.eval_eq_true_iff _ _).mp yes
    exact ⟨[l] :: old,List.mem_flatMap.mpr ⟨old,known,List.mem_map.mpr ⟨l,inside,rfl⟩⟩,
      by simp [CNF.eval_cons,Clause.eval_cons,hit,model]⟩

private theorem fold_eval (todo : CNF Nat) (pool : Pool) (x : Nat → Bool) :
    (∃ branch ∈ todo.foldl expand pool, CNF.eval x branch = true) ↔
      todo.eval x = true ∧ (∃ branch ∈ pool, CNF.eval x branch = true) := by
  induction todo generalizing pool with
  | nil => simp
  | cons row rest ih =>
    rw [List.foldl_cons,ih,expand_eval,CNF.eval_cons,Bool.and_eq_true]
    tauto

theorem choices_cover (todo : CNF Nat) : Covers (choices todo) todo := by
  intro x
  simpa [choices] using fold_eval todo [[]] x

theorem expand_length (pool : Pool) (row : Clause Nat) :
    (expand pool row).length = pool.length * row.length := by
  simp [expand,List.length_flatMap]

private theorem fold_length (todo : CNF Nat) (pool : Pool)
    (wide : ∀ r ∈ todo, r.length ≤ 3) :
    (todo.foldl expand pool).length ≤ pool.length*3^todo.length := by
  induction todo generalizing pool with
  | nil => simp
  | cons r rest ih =>
    have local_ := wide r List.mem_cons_self
    have tail : ∀ c ∈ rest, c.length ≤ 3 := fun c found => wide c (List.mem_cons_of_mem _ found)
    calc
      ((r :: rest).foldl expand pool).length ≤ (expand pool r).length*3^rest.length := ih _ tail
      _ ≤ (pool.length*3)*3^rest.length := by
        rw [expand_length]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ local_)
      _ = pool.length*3^(r :: rest).length := by
        simp only [List.length_cons,pow_succ]
        ac_rfl

theorem choices_bound (todo : CNF Nat) (wide : ∀ r ∈ todo, r.length ≤ 3) :
    (choices todo).length ≤ 3^todo.length := by
  simpa [choices] using fold_length todo [[]] wide

private theorem expand_binary {pool : Pool} {row : Clause Nat}
    (narrow : ∀ b ∈ pool, LocalBinary.Binary b) :
    ∀ b ∈ expand pool row, LocalBinary.Binary b := by
  intro b used r hr
  obtain ⟨old,known,selected⟩ := List.mem_flatMap.mp used
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp selected
  rcases List.mem_cons.mp hr with rfl | remaining
  · simp
  · exact narrow _ known r remaining

private theorem fold_binary (todo : CNF Nat) (pool : Pool) (narrow : ∀ b ∈ pool, LocalBinary.Binary b) :
    ∀ b ∈ todo.foldl expand pool, LocalBinary.Binary b := by
  induction todo generalizing pool with
  | nil => exact narrow
  | cons r rest ih => exact ih (expand pool r) (expand_binary narrow)

theorem choices_binary (todo : CNF Nat) : ∀ b ∈ choices todo, LocalBinary.Binary b :=
  fold_binary todo [[]] (by simp [LocalBinary.Binary])

def expandBounded (limit : Nat) (state : Option Pool) (row : Clause Nat) : Option Pool :=
  state.bind fun pool =>
    if pool.length * row.length ≤ limit then some (expand pool row) else none

def enumerate (limit : Nat) (todo : CNF Nat) : Option Pool :=
  todo.foldl (expandBounded limit) (if 1 ≤ limit then some [[]] else none)

private theorem fold_bounded_same (limit : Nat) (todo : CNF Nat) (state : Option Pool) {pool : Pool}
    (pass : todo.foldl (expandBounded limit) state = some pool) :
    ∃ seed, state = some seed ∧ todo.foldl expand seed = pool := by
  induction todo generalizing state with
  | nil => exact ⟨pool,pass,rfl⟩
  | cons r rest ih =>
    obtain ⟨seed,found,now⟩ := ih (expandBounded limit state r) pass
    cases state with
    | none => simp [expandBounded] at found
    | some before =>
      by_cases ok : before.length*r.length ≤ limit
      · have eq : expand before r = seed := by simpa [expandBounded,ok] using found
        exact ⟨before,rfl,by simpa only [List.foldl_cons,eq] using now⟩
      · simp [expandBounded,ok] at found

theorem enumerate_same (limit : Nat) (todo : CNF Nat) {pool : Pool}
    (pass : enumerate limit todo = some pool) : pool = choices todo := by
  obtain ⟨seed,found,eq⟩ := fold_bounded_same limit todo _ pass
  by_cases ok : 1 ≤ limit
  · have root : ([[]] : Pool) = seed := by simpa [ok] using found
    exact eq.symm.trans (congrArg (fun x => todo.foldl expand x) root.symm)
  · simp [ok] at found

private theorem fold_fits (limit : Nat) (todo : CNF Nat) (pool : Pool)
    (wide : ∀ r ∈ todo, r.length ≤ 3) (fits : pool.length*3^todo.length ≤ limit) :
    todo.foldl (expandBounded limit) (some pool) = some (todo.foldl expand pool) := by
  induction todo generalizing pool with
  | nil => rfl
  | cons r rest ih =>
    have rows : ∀ c ∈ rest, c.length ≤ 3 := fun c found => wide c (List.mem_cons_of_mem _ found)
    have bound : (expand pool r).length*3^rest.length ≤ limit := by
      rw [expand_length]
      calc
        (pool.length*r.length)*3^rest.length ≤ (pool.length*3)*3^rest.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left pool.length (wide r List.mem_cons_self))
        _ = pool.length*3^(r :: rest).length := by simp only [List.length_cons,pow_succ]; ac_rfl
        _ ≤ limit := fits
    have stepFits : pool.length*r.length ≤ limit := by
      rw [← expand_length]
      have positive : 1 ≤ 3^rest.length := Nat.one_le_pow _ _ (by decide)
      exact (by simpa using Nat.mul_le_mul_left (expand pool r).length positive : _ ≤ _).trans bound
    simpa only [List.foldl_cons,expandBounded,Option.bind_some,ite_eq_left stepFits] using
      ih (expand pool r) rows bound

theorem enumerate_fits (limit : Nat) (todo : CNF Nat) (wide : ∀ r ∈ todo, r.length ≤ 3)
    (fits : 3^todo.length ≤ limit) : enumerate limit todo = some (choices todo) := by
  have one : 1 ≤ limit := (Nat.one_le_pow _ _ (by decide)).trans fits
  unfold enumerate choices
  rw [ite_eq_left one]
  exact fold_fits limit todo [[]] wide (by simpa using fits)

end CanonicalResidual.BatchBinary

#print axioms CanonicalResidual.BatchBinary.choices_cover
#print axioms CanonicalResidual.BatchBinary.choices_bound
#print axioms CanonicalResidual.BatchBinary.enumerate_same
#print axioms CanonicalResidual.BatchBinary.enumerate_fits
