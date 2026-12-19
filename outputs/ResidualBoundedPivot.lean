import ResidualPairProjection

/-! Keep exact projections whose new rows have width at most three and reduce the row count. -/
namespace CanonicalResidual.BoundedPivot

open Cslib.Logic.PL

abbrev Input := CNF Nat × Nat

def endpoints (p : Input) : PairProjection.Input := (p.1, (p.2, p.2))

abbrev localRows (p : Input) : CNF Nat := PairProjection.localRows (endpoints p)
abbrev outsideRows (p : Input) : CNF Nat := PairProjection.outsideRows (endpoints p)

def phase (p : Input) (b : Bool) : CNF Nat := (localRows p).restrict p.2 b

def summary (p : Input) : CNF Nat :=
  (PairProjection.disjoin (phase p false) (phase p true)).map List.dedup

def output (p : Input) : CNF Nat := outsideRows p ++ summary p

def admissible (p : Input) : Bool :=
  if decide ((phase p false).length * (phase p true).length < (localRows p).length) then
    (summary p).all (fun r => decide (r.length ≤ 3))
  else false

theorem summary_length (p : Input) :
    (summary p).length = (phase p false).length * (phase p true).length := by
  rw [summary, List.length_map, PairProjection.disjoin_length]

theorem summary_bound (p : Input) : (summary p).length ≤ (localRows p).length ^ 2 := by
  rw [summary_length, pow_two]
  exact Nat.mul_le_mul (CNF.length_restrict_le ..) (CNF.length_restrict_le ..)

private theorem clause_dedup_eval (r : Clause Nat) (a : Nat → Bool) :
    Clause.eval a r.dedup = r.eval a := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  simp only [List.mem_dedup]

theorem summary_eval (p : Input) (a : Nat → Bool) :
    (summary p).eval a = true ↔ ∃ b : Bool, (localRows p).eval (Function.update a p.2 b) = true := by
  have same : (summary p).eval a = (PairProjection.disjoin (phase p false) (phase p true)).eval a := by
    rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff, summary]
    simp only [List.forall_mem_map, clause_dedup_eval]
  rw [same, PairProjection.disjoin_eval]
  simp only [phase, CNF.eval_restrict, Bool.exists_bool]

theorem outside_notMem (p : Input) : p.2 ∉ (outsideRows p).vars := by
  intro h
  obtain ⟨r, hr, b, hb⟩ := CNF.mem_vars.mp h
  have outside := (List.mem_filter.mp hr).2
  have inside : PairProjection.touches (p.2, p.2) r = true :=
    List.any_eq_true.mpr ⟨(p.2,b), hb, by simp⟩
  change !PairProjection.touches (p.2,p.2) r = true at outside
  simp [inside] at outside

theorem output_exact (p : Input) (a : Nat → Bool) :
    (output p).eval a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true := by
  have outside_same (b : Bool) :
      (outsideRows p).eval (Function.update a p.2 b) = (outsideRows p).eval a := by
    rw [← CNF.eval_restrict, CNF.restrict_eq_self_of_notMem_vars (outside_notMem p)]
  have split (b : Bool) : p.1.eval (Function.update a p.2 b) = true ↔
      (localRows p).eval (Function.update a p.2 b) = true ∧ (outsideRows p).eval a = true := by
    rw [← outside_same b]
    exact PairProjection.eval_filter_split p.1 (PairProjection.touches (p.2,p.2)) _
  rw [output, CNF.eval_append, Bool.and_eq_true, summary_eval]
  constructor
  · rintro ⟨outside, b, inside⟩
    exact ⟨b, (split b).mpr ⟨inside,outside⟩⟩
  · rintro ⟨b, good⟩
    obtain ⟨inside,outside⟩ := (split b).mp good
    exact ⟨outside,b,inside⟩

theorem output_sat (p : Input) : (output p).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a, model⟩
    obtain ⟨b, h⟩ := (output_exact p a).mp model
    exact ⟨_, h⟩
  · rintro ⟨a, model⟩
    refine ⟨a, (output_exact p a).mpr ⟨a p.2, ?_⟩⟩
    rwa [Function.update_eq_self]

theorem admissible_parts {p : Input} (h : admissible p = true) :
    (summary p).length < (localRows p).length ∧ ∀ r ∈ summary p, r.length ≤ 3 := by
  unfold admissible at h
  split at h
  · rename_i smaller
    exact ⟨by simpa only [summary_length] using of_decide_eq_true smaller,
      fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)⟩
  · contradiction

theorem output_decreases {p : Input} (h : admissible p = true) :
    (output p).length < p.1.length := by
  have split : p.1.length = (localRows p).length + (outsideRows p).length := by
    simpa [localRows, outsideRows, PairProjection.localRows, PairProjection.outsideRows, endpoints,
      List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP (PairProjection.touches (p.2,p.2)) (l := p.1)
  have fewer := (admissible_parts h).1
  simp only [output, List.length_append]
  omega

theorem output_row_cases {p : Input} (h : admissible p = true) {r : Clause Nat} (hr : r ∈ output p) :
    r ∈ p.1 ∨ r.length ≤ 3 := by
  rcases List.mem_append.mp hr with old | added
  · exact Or.inl (List.mem_filter.mp old).1
  · exact Or.inr ((admissible_parts h).2 r added)

theorem output_literals {p : Input} : (output p).flatten ⊆ p.1.flatten := by
  intro l hl
  obtain ⟨r, hr, hlr⟩ := List.mem_flatten.mp hl
  rcases List.mem_append.mp hr with old | added
  · exact List.mem_flatten.mpr ⟨r, (List.mem_filter.mp old).1, hlr⟩
  · obtain ⟨raw, listed, rfl⟩ := List.mem_map.mp added
    have fromPhase (b : Bool) {c : Clause Nat} (hc : c ∈ phase p b) (hlc : l ∈ c) :
        l ∈ p.1.flatten := by
      obtain ⟨original, hOriginal, _, rfl⟩ := CNF.mem_restrict.mp hc
      exact List.mem_flatten.mpr ⟨original, (List.mem_filter.mp hOriginal).1, (List.mem_filter.mp hlc).1⟩
    obtain ⟨c, hc, tail⟩ := List.mem_flatMap.mp listed
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp tail
    rcases List.mem_append.mp (List.mem_dedup.mp hlr) with left | right
    · exact fromPhase false hc left
    · exact fromPhase true hd right

theorem output_notMem (p : Input) : p.2 ∉ (output p).vars := by
  intro used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with outside | inside
  · exact outside_notMem p (CNF.mem_vars.mpr ⟨r,outside,b,hb⟩)
  · obtain ⟨source,hs,rfl⟩ := List.mem_map.mp inside
    obtain ⟨l,hl,tail⟩ := List.mem_flatMap.mp hs
    obtain ⟨other,fromRight,rfl⟩ := List.mem_map.mp tail
    rcases List.mem_append.mp (List.mem_dedup.mp hb) with left | right
    · exact CNF.notMem_vars_restrict (localRows p) p.2 false (CNF.mem_vars.mpr ⟨l,hl,b,left⟩)
    · exact CNF.notMem_vars_restrict (localRows p) p.2 true (CNF.mem_vars.mpr ⟨other,fromRight,b,right⟩)

def pick (f : CNF Nat) : Option Nat := f.vars.find? (fun v => admissible (f,v))

def reduce (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => output (f,v))

theorem picked_admissible {f : CNF Nat} {v : Nat} (h : pick f = some v) :
    admissible (f,v) = true := List.find?_some (p := fun u => admissible (f,u)) h

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  cases h : pick f with
  | none => simp [reduce, h]
  | some v => simpa [reduce, h] using output_sat (f,v)

theorem reduce_decreases {f : CNF Nat} {v : Nat} (h : pick f = some v) :
    (reduce f).length < f.length := by
  simpa [reduce, h] using output_decreases (picked_admissible h)

theorem reduce_row_cases {f : CNF Nat} {r : Clause Nat} (hr : r ∈ reduce f) :
    r ∈ f ∨ r.length ≤ 3 := by
  cases h : pick f with
  | none => exact Or.inl (by simpa [reduce, h] using hr)
  | some v => exact output_row_cases (picked_admissible h) (by simpa [reduce, h] using hr)

theorem reduce_literals (f : CNF Nat) : (reduce f).flatten ⊆ f.flatten := by
  cases h : pick f with
  | none => simp [reduce, h]
  | some v => simpa [reduce, h] using (output_literals (p := (f,v)))

theorem reduce_length (f : CNF Nat) : (reduce f).length ≤ f.length := by
  cases h : pick f with
  | none => simp [reduce, h]
  | some v => exact (reduce_decreases h).le

private theorem iterate_fixed_of_none {f : CNF Nat} (h : pick f = none) (n : Nat) :
    reduce^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih, reduce, h]

theorem iterate_fixed (n : Nat) (f : CNF Nat) (enough : f.length ≤ n) :
    pick (reduce^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    have empty : f = [] := List.length_eq_zero_iff.mp (by omega)
    subst f
    rfl
  | succ n ih =>
    cases h : pick f with
    | none => rw [iterate_fixed_of_none h, h]
    | some v =>
      rw [Function.iterate_succ_apply]
      exact ih _ (by have smaller := reduce_decreases h; omega)

abbrev Stage := Bool × CNF Nat

def advance (s : Stage) : Stage :=
  if s.1 then s else (pick s.2).elim (true,s.2) (fun v => (false,output (s.2,v)))

def finishedSound (s : Stage) : Prop := s.1 = true → pick s.2 = none

theorem advance_sound {s : Stage} (ok : finishedSound s) : finishedSound (advance s) := by
  rcases s with ⟨flag,f⟩
  cases flag
  · cases h : pick f <;> simp [advance, finishedSound, h]
  · simpa [advance] using ok

theorem advance_formula {s : Stage} (ok : finishedSound s) : (advance s).2 = reduce s.2 := by
  rcases s with ⟨flag,f⟩
  cases flag
  · cases h : pick f <;> simp [advance, reduce, h]
  · simp [advance, reduce, ok rfl]

private theorem trace (f : CNF Nat) (n : Nat) :
    finishedSound (advance^[n] (false,f)) ∧ (advance^[n] (false,f)).2 = reduce^[n] f := by
  induction n with
  | zero => exact ⟨by simp [finishedSound], rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨advance_sound ih.1, (advance_formula ih.1).trans (congrArg reduce ih.2)⟩

def prepareState (f : CNF Nat) : Stage := advance^[f.length+1] (false,f)

def prepare (f : CNF Nat) : CNF Nat := (prepareState f).2

theorem prepare_fixed (f : CNF Nat) : pick (prepare f) = none := by
  rw [prepare, prepareState, (trace f _).2]
  exact iterate_fixed _ _ (by omega)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  rw [prepare, prepareState, (trace f _).2]
  generalize (f.length+1) = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', reduce_sat, ih]

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ prepare f, r.length ≤ 3 := by
  rw [prepare, prepareState, (trace f _).2]
  generalize (f.length+1) = n
  induction n with
  | zero => exact width
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro r hr
    exact (reduce_row_cases hr).elim (ih r) id

end CanonicalResidual.BoundedPivot

#print axioms CanonicalResidual.BoundedPivot.output_exact
#print axioms CanonicalResidual.BoundedPivot.output_decreases
#print axioms CanonicalResidual.BoundedPivot.output_literals
#print axioms CanonicalResidual.BoundedPivot.prepare_fixed
#print axioms CanonicalResidual.BoundedPivot.prepare_sat
#print axioms CanonicalResidual.BoundedPivot.prepare_width
