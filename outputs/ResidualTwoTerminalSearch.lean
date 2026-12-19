import ResidualTwoTerminalProjection

/-! Search for and repeatedly eliminate bounded interiors with two boundary names. -/
namespace CanonicalResidual.TwoTerminal

open Cslib.Logic.PL Cslib.Complexity

abbrev Seed := Ends × Nat
abbrev Region := Ends × Names

def insideRow (border : Ends) (inside : Names) (r : Clause Nat) : Bool :=
  r.all fun l => inside.contains l.1 || l.1 == border.1 || l.1 == border.2

def checkLayout (fits : Bool) (f : CNF Nat) (q : Region) : Bool :=
  (q.1.1 != q.1.2) &&
    (!q.2.contains q.1.1) && (!q.2.contains q.1.2) &&
    (!q.2.isEmpty) && (q.2.all f.distinctVars.contains) &&
    fits && (localRows f q.2).all (insideRow q.1 q.2)

def valid (k : Nat) (f : CNF Nat) (q : Region) : Bool :=
  checkLayout (decide (q.2.length ≤ k)) f q

theorem valid_iff (k : Nat) (f : CNF Nat) (q : Region) :
    valid k f q = true ↔ Allowed f k q.1 q.2 := by
  have inclusion : (∀ v ∈ q.2, v ∈ f.distinctVars) ↔ q.2 ⊆ f.distinctVars :=
    ⟨fun h _ hv => h _ hv,fun h _ hv => h hv⟩
  simp [valid,checkLayout,Allowed,Closed,insideRow,List.all_eq_true,and_assoc,or_assoc,inclusion]

theorem checkLayout_iff (f : CNF Nat) (q : Region) :
    checkLayout true f q = true ↔ Allowed f q.2.length q.1 q.2 := by
  simpa [valid] using valid_iff q.2.length f q

def seeds (names : Names) : List Seed :=
  names.flatMap fun x => names.flatMap fun y => names.map fun v => ((x,y),v)

theorem mem_seeds {names : Names} {q : Seed} :
    q ∈ seeds names ↔ q.1.1 ∈ names ∧ q.1.2 ∈ names ∧ q.2 ∈ names := by
  obtain ⟨⟨x,y⟩,v⟩ := q
  simp [seeds, List.mem_flatMap, List.mem_map, and_assoc, and_left_comm]

theorem seeds_length (names : Names) : (seeds names).length = names.length ^ 3 := by
  simp [seeds, List.length_flatMap, List.map_const', pow_succ, Nat.mul_comm]

def propose (k : Nat) (f : CNF Nat) (q : Seed) : Region :=
  (q.1,flood k f q.1 q.2)

def candidates (k : Nat) (f : CNF Nat) : List Region :=
  (seeds f.distinctVars).map (propose k f)

theorem candidates_length (k : Nat) (f : CNF Nat) : (candidates k f).length = f.numVars ^ 3 := by
  rw [candidates, List.length_map, seeds_length, CNF.length_distinctVars]

def first (k : Nat) (f : CNF Nat) : Option Region :=
  (candidates k f).find? (valid k f)

theorem first_spec {k : Nat} {f : CNF Nat} {q : Region} (found : first k f = some q) :
    Allowed f k q.1 q.2 ∧ q.1.1 ∈ f.distinctVars ∧ q.1.2 ∈ f.distinctVars := by
  have pass := (valid_iff k f q).mp (List.find?_some (p := valid k f) found)
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some (show
    (candidates k f).find? (valid k f) = some q from found))
  subst q
  have active := mem_seeds.mp hs
  exact ⟨pass,active.1,active.2.1⟩

theorem candidate_of_allowed {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names} {seed : Nat}
    (left : border.1 ∈ f.distinctVars) (right : border.2 ∈ f.distinctVars)
    (ok : Allowed f k border inside) (start : seed ∈ inside) :
    (border,flood k f border seed) ∈ candidates k f ∧
      Allowed f k border (flood k f border seed) ∧ flood k f border seed ⊆ inside := by
  refine ⟨List.mem_map.mpr ⟨(border,seed),mem_seeds.mpr ⟨left,right,ok.2.2.2.2.1 start⟩,rfl⟩,
    flood_allowed ok start,flood_least ok.2.2.2.2.2.2 start⟩

theorem first_complete {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names}
    (left : border.1 ∈ f.distinctVars) (right : border.2 ∈ f.distinctVars) (ok : Allowed f k border inside) :
    ∃ q, first k f = some q := by
  obtain ⟨seed,hseed⟩ := List.exists_mem_of_ne_nil inside ok.2.2.2.1
  obtain ⟨listed,allowed,_⟩ := candidate_of_allowed left right ok hseed
  cases h : first k f with
  | none =>
    have no := List.find?_eq_none.mp (show (candidates k f).find? (valid k f) = none from h) _ listed
    rw [(valid_iff ..).mpr allowed] at no
    contradiction
  | some q => exact ⟨q,rfl⟩

theorem summary_length (k : Nat) (f : CNF Nat) (border : Ends) (inside : Names) :
    (summary k f border inside).length ≤ 4 := by
  simpa only [summary, List.length_map, show bits.length = 4 from rfl] using
    (List.length_filter_le (l := bits) (fun p => Probe.scan k (specification f border inside p.1 p.2)))

theorem reduce_vars {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names}
    (ok : Allowed f k border inside) (left : border.1 ∈ f.distinctVars) (right : border.2 ∈ f.distinctVars) :
    ∀ v ∈ (reduceAt k f border inside).distinctVars, v ∈ f.distinctVars ∧ v ∉ inside := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  rcases List.mem_append.mp hr with outer | new
  · exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_outside.mp outer).1,b,hl⟩),
      (mem_outside.mp outer).2 (v,b) hl⟩
  · obtain ⟨p,rfl⟩ := summary_row new
    simp only [forbidden, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨left,ok.2.1⟩
    · exact ⟨right,ok.2.2.1⟩

theorem reduce_width {k width : Nat} {f : CNF Nat} {border : Ends} {inside : Names}
    (wide : 2 ≤ width) (old : ∀ r ∈ f, r.length ≤ width) :
    ∀ r ∈ reduceAt k f border inside, r.length ≤ width := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact old r (mem_outside.mp h).1
  · obtain ⟨p,rfl⟩ := summary_row h
    exact wide

theorem reduce_decreases {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names}
    (ok : Allowed f k border inside) (left : border.1 ∈ f.distinctVars) (right : border.2 ∈ f.distinctVars) :
    (reduceAt k f border inside).numVars < f.numVars := by
  obtain ⟨seed,hseed⟩ := List.exists_mem_of_ne_nil inside ok.2.2.2.1
  have subset : (reduceAt k f border inside).distinctVars.toFinset ⊆ f.distinctVars.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr ((reduce_vars ok left right v (List.mem_toFinset.mp hv)).1)
  have missing : seed ∈ f.distinctVars.toFinset := List.mem_toFinset.mpr (ok.2.2.2.2.1 hseed)
  have absent : seed ∉ (reduceAt k f border inside).distinctVars.toFinset := fun h =>
    (reduce_vars ok left right seed (List.mem_toFinset.mp h)).2 hseed
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨subset,fun eq => absent (eq.symm ▸ missing)⟩)
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _), CNF.length_distinctVars] using strict

def step (k : Nat) (f : CNF Nat) : CNF Nat :=
  match first k f with
  | none => f
  | some q => reduceAt k f q.1 q.2

theorem step_sat (k : Nat) (f : CNF Nat) : (step k f).Satisfiable ↔ f.Satisfiable := by
  cases found : first k f with
  | none => simp [step,found]
  | some q => simpa only [step,found] using reduceAt_sat (first_spec found).1

theorem step_vars (k : Nat) (f : CNF Nat) : (step k f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  cases found : first k f with
  | none => simpa only [step,found] using hv
  | some q =>
    obtain ⟨ok,left,right⟩ := first_spec found
    exact (reduce_vars ok left right v (by simpa only [step,found] using hv)).1

theorem step_decreases {k : Nat} {f : CNF Nat} {q : Region} (found : first k f = some q) :
    (step k f).numVars < f.numVars := by
  obtain ⟨ok,left,right⟩ := first_spec found
  simpa only [step,found] using reduce_decreases ok left right

theorem step_width (k : Nat) {f : CNF Nat} {w : Nat} (wide : 2 ≤ w)
    (old : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ step k f, r.length ≤ w := by
  cases found : first k f with
  | none => simpa only [step,found] using old
  | some q => simpa only [step,found] using reduce_width (k := k) (border := q.1) (inside := q.2) wide old

def run (k : Nat) (f : CNF Nat) : CNF Nat := (step k)^[f.distinctVars.length] f

theorem iterate_sat (k fuel : Nat) (f : CNF Nat) : ((step k)^[fuel] f).Satisfiable ↔ f.Satisfiable := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih => simpa only [Function.iterate_succ_apply] using (ih (step k f)).trans (step_sat k f)

theorem run_sat (k : Nat) (f : CNF Nat) : (run k f).Satisfiable ↔ f.Satisfiable := iterate_sat ..

theorem iterate_width (k fuel : Nat) {f : CNF Nat} {w : Nat} (wide : 2 ≤ w)
    (old : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ (step k)^[fuel] f, r.length ≤ w := by
  induction fuel generalizing f with
  | zero => exact old
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_width k wide old)

theorem run_width (k : Nat) {f : CNF Nat} {w : Nat} (wide : 2 ≤ w)
    (old : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ run k f, r.length ≤ w := iterate_width k _ wide old

private theorem iterate_fixed (k fuel : Nat) (f : CNF Nat) (stable : first k f = none) :
    (step k)^[fuel] f = f := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa only [Function.iterate_succ_apply, step, stable] using ih

theorem fixed_of_fuel (k fuel : Nat) (f : CNF Nat) (enough : f.numVars ≤ fuel) :
    first k ((step k)^[fuel] f) = none := by
  induction fuel generalizing f with
  | zero =>
    cases found : first k f with
    | none => exact found
    | some q => have descent := step_decreases found; omega
  | succ fuel ih =>
    cases found : first k f with
    | none => rw [iterate_fixed k _ f found, found]
    | some q =>
      have descent := step_decreases found
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem run_fixed (k : Nat) (f : CNF Nat) : first k (run k f) = none :=
  fixed_of_fuel k _ f (by rw [CNF.length_distinctVars])

end CanonicalResidual.TwoTerminal

#print axioms CanonicalResidual.TwoTerminal.first_complete
#print axioms CanonicalResidual.TwoTerminal.candidates_length
#print axioms CanonicalResidual.TwoTerminal.run_sat
#print axioms CanonicalResidual.TwoTerminal.run_fixed
