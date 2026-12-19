import AffineConditionalSyndromeSharedPureNative

/-! A binary implicational base can collapse a whole panel before forming pairs. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedPivot

open Cslib.Logic.PL Cslib.Complexity SharedChoice

def binaryPart (f : CNF Nat) : CNF Nat := f.filter fun c => decide (c.length ≤ 2)

def testQuery (base : CNF Nat) (c : Clause Nat) (l : Literal Nat) : CNF Nat :=
  (base ++ deny c) ++ [[l]]

def witnesses (base side : CNF Nat) (p : Clause Nat) : Bool :=
  side.all fun c => p.all fun l => !TwoSAT.solve (testQuery base c l)

def front (base side : CNF Nat) : CNF Nat :=
  match side.find? (witnesses base side) with
  | none => side
  | some p => [p]

def part (gs : Groups) (mode : Bool) : CNF Nat :=
  front (binaryPart (independent gs)) (panel gs mode)

def pool (gs : Groups) : List (CNF Nat) :=
  let left := part gs false
  let right := part gs true
  left.flatMap fun l => right.map (countercheck (independent gs) l)

private theorem testQuery_width {base : CNF Nat} (small : ∀ c ∈ base, c.length ≤ 2)
    (r : Clause Nat) (l : Literal Nat) : ∀ c ∈ testQuery base r l, c.length ≤ 2 := by
  intro c use
  simp only [testQuery,List.mem_append,List.mem_singleton] at use
  rcases use with (h | h) | rfl
  · exact small c h
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    simp
  · simp

private theorem clauseOff (c : Clause Nat) (a : Nat → Bool) :
    (deny c).eval a = true ↔ c.eval a ≠ true := by
  have different (u v : Bool) : (u = !v) ↔ u ≠ v := by cases u <;> cases v <;> decide
  rw [CNF.eval_eq_true_iff,ne_eq,Clause.eval_eq_true_iff]
  simp only [deny,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval,beq_iff_eq,different]
  constructor
  · rintro h ⟨l,hl,yes⟩
    exact h l hl yes
  · intro off l hl yes
    exact off ⟨l,hl,yes⟩

theorem witnesses_exact {base side : CNF Nat} (small : ∀ c ∈ base, c.length ≤ 2) (p : Clause Nat) :
    witnesses base side p = true ↔
      ∀ a : Nat → Bool, base.eval a = true → p.eval a = true → side.eval a = true := by
  simp only [witnesses,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro cert a baseOK pOK
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    by_contra miss
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp pOK
    have d : (deny r).eval a = true := (clauseOff r a).mpr miss
    have model : (testQuery base r l).Satisfiable := ⟨a,by
      simp [testQuery,CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Literal.eval,baseOK,d,hit]⟩
    have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨testQuery_width small r l,model⟩
    rw [cert r hr l hl] at yes
    exact Bool.false_ne_true yes
  · intro implication r hr l hl
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    simp only [testQuery,CNF.eval_append,Bool.and_eq_true] at model
    have sign : a l.1 = l.2 := by
      simpa [CNF.eval_cons,Clause.eval_cons,Literal.eval] using model.2
    have hit := (CNF.eval_eq_true_iff ..).mp
      (implication a model.1.1 ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,sign⟩)) r hr
    exact ((clauseOff r a).mp model.1.2) hit

theorem front_subset (base side : CNF Nat) : front base side ⊆ side := by
  cases seen : side.find? (witnesses base side) with
  | none => simp [front,seen]
  | some p =>
    intro c hc
    have same : c = p := by simpa [front,seen] using hc
    simpa only [same] using List.mem_of_find?_eq_some seen

theorem front_exact {base side : CNF Nat} (small : ∀ c ∈ base, c.length ≤ 2)
    {a : Nat → Bool} (baseOK : base.eval a = true) :
    (front base side).eval a = true ↔ side.eval a = true := by
  cases seen : side.find? (witnesses base side) with
  | none => simp [front,seen]
  | some p =>
    have pivot := List.find?_some seen
    have rule := (witnesses_exact small p).mp pivot
    have used := List.mem_of_find?_eq_some seen
    simp only [front,seen,CNF.eval_cons,CNF.eval_nil,Bool.and_true]
    exact ⟨rule a baseOK,fun yes => (CNF.eval_eq_true_iff ..).mp yes p used⟩

theorem front_single {base side : CNF Nat} {p : Clause Nat} (used : p ∈ side)
    (cert : witnesses base side p = true) : (front base side).length = 1 := by
  cases seen : side.find? (witnesses base side) with
  | none =>
    have no := List.find?_eq_none.mp seen p used
    rw [cert] at no
    contradiction
  | some q => simp [front,seen]

theorem front_length (base side : CNF Nat) : (front base side).length ≤ side.length := by
  cases seen : side.find? (witnesses base side) with
  | none => simp [front,seen]
  | some p =>
    have nz : side ≠ [] := by
      intro h
      simpa [h] using List.mem_of_find?_eq_some seen
    simp only [front,seen,List.length_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (fun h => nz (List.length_eq_zero_iff.mp h))

private theorem binaryPart_width (f : CNF Nat) : ∀ c ∈ binaryPart f, c.length ≤ 2 := by
  intro c hc
  exact of_decide_eq_true (List.mem_filter.mp hc).2

theorem part_exact {gs : Groups} {a : Nat → Bool} (yes : (independent gs).eval a = true) (mode : Bool) :
    (part gs mode).eval a = true ↔ (panel gs mode).eval a = true :=
  front_exact (binaryPart_width _) ((CNF.eval_eq_true_iff ..).mpr
    fun c hc => (CNF.eval_eq_true_iff ..).mp yes c (List.mem_filter.mp hc).1)

theorem pool_exact (gs : Groups) : ¬ Safe gs ↔ ∃ f ∈ pool gs, f.Satisfiable := by
  constructor
  · intro bad
    have failure : ∃ a : Nat → Bool, (independent gs).eval a = true ∧ ¬ Shared gs a := by
      by_contra none
      apply bad
      intro a
      refine ⟨fun yes => ?_,shared_sound⟩
      by_contra miss
      exact none ⟨a,yes,miss⟩
    obtain ⟨a,model,badPanel⟩ := failure
    have off (m : Bool) : (part gs m).eval a ≠ true :=
      fun yes => badPanel ⟨m,(part_exact model m).mp yes⟩
    have get (m : Bool) : ∃ c ∈ part gs m, c.eval a ≠ true := by
      by_contra no
      apply off m
      exact (CNF.eval_eq_true_iff ..).mpr (fun c hc => by
        by_contra miss
        exact no ⟨c,hc,miss⟩)
    obtain ⟨l,hl,missingL⟩ := get false
    obtain ⟨r,hr,missingR⟩ := get true
    refine ⟨countercheck (independent gs) l r,List.mem_flatMap.mpr ⟨l,hl,List.mem_map_of_mem hr⟩,a,?_⟩
    simp only [countercheck,CNF.eval_append,Bool.and_eq_true]
    exact ⟨⟨model,(clauseOff ..).mpr missingL⟩,(clauseOff ..).mpr missingR⟩
  · rintro ⟨f,hf,a,model⟩ safe
    obtain ⟨l,hl,rest⟩ := List.mem_flatMap.mp hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
    simp only [countercheck,CNF.eval_append,Bool.and_eq_true] at model
    obtain ⟨m,full⟩ := (safe a).mp model.1.1
    have partOK := (part_exact model.1.1 m).mpr full
    cases m
    · exact (clauseOff ..).mp model.1.2 ((CNF.eval_eq_true_iff ..).mp partOK l hl)
    · exact (clauseOff ..).mp model.2 ((CNF.eval_eq_true_iff ..).mp partOK r hr)

theorem pool_length (gs : Groups) : (pool gs).length = (part gs false).length * (part gs true).length := by
  simp [pool,List.length_flatMap,List.map_const',List.sum_replicate]

theorem pool_no_growth (gs : Groups) : (pool gs).length ≤ gs.length^2 := by
  rw [pool_length,pow_two]
  have bound (mode : Bool) : (part gs mode).length ≤ gs.length := by
    simpa [part,panel] using front_length (binaryPart (independent gs)) (panel gs mode)
  exact Nat.mul_le_mul (bound false) (bound true)

theorem pool_width {gs : Groups} (width : ∀ c ∈ independent gs, c.length ≤ 3)
    {f : CNF Nat} (hf : f ∈ pool gs) : ∀ c ∈ f, c.length ≤ 3 := by
  obtain ⟨l,_,rest⟩ := List.mem_flatMap.mp hf
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp rest
  intro c hc
  simp only [countercheck,List.mem_append] at hc
  rcases hc with (base | left) | right
  · exact width c base
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    simp
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
    simp

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedPivot
