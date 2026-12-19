import ResidualPairOneBoundary

namespace CanonicalResidual.PairProjection.OneBoundary

open Cslib.Logic.PL

set_option maxHeartbeats 1350000
set_option maxRecDepth 4800

theorem local_contains_left {p : Input} (used : p.2.1 ∈ p.1.vars) :
    ∃ c,c ∈ localRows p := by
  obtain ⟨c,hc,b,h⟩ := CNF.mem_vars.mp used
  exact ⟨c,List.mem_filter.mpr ⟨hc,List.any_eq_true.mpr ⟨(p.2.1,b),h,by simp⟩⟩⟩

private theorem outside_excludes {p : Input} {v : Nat} (seen : v ∈ (outsideRows p).vars) :
    v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨c,hc,b,has⟩ := CNF.mem_vars.mp seen
  obtain ⟨old,h⟩ := List.mem_filter.mp hc
  refine ⟨CNF.mem_vars.mpr ⟨c,old,b,has⟩,?_⟩
  constructor
  · intro eq
    have touchesIt : touches p.2 c = true := List.any_eq_true.mpr ⟨(v,b),has,by simp [eq]⟩
    simp [touchesIt] at h
  · intro eq
    have touchesIt : touches p.2 c = true := List.any_eq_true.mpr ⟨(v,b),has,by simp [eq]⟩
    simp [touchesIt] at h

private theorem local_vars {p : Input} {v : Nat} (seen : v ∈ (localRows p).vars) :
    v ∈ p.1.vars := by
  obtain ⟨c,hc,b,h⟩ := CNF.mem_vars.mp seen
  exact CNF.mem_vars.mpr ⟨c,(List.mem_filter.mp hc).1,b,h⟩

private theorem new_scope {p : Input} {table : CNF Nat} (found : summary p = some table) :
    ∀ v ∈ table.vars,v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  intro v used
  rcases summary_shape found with rfl | rfl | ⟨j,hj,b,rfl⟩
  · simp [CNF.vars] at used
  · simp [CNF.vars] at used
  · have eq : v = j := by simpa [CNF.vars] using used
    subst v
    obtain ⟨inside,left,right⟩ := mem_boundary.mp hj
    exact ⟨local_vars inside,left,right⟩

theorem contract_scope {p : Input} {out : CNF Nat} (found : contract p = some out) :
    ∀ v ∈ out.vars,v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨table,read,rfl⟩ := Option.map_eq_some_iff.mp found
  intro v seen
  obtain ⟨c,hc,b,literal⟩ := CNF.mem_vars.mp seen
  rcases List.mem_append.mp hc with outside | summary
  · exact outside_excludes (CNF.mem_vars.mpr ⟨c,outside,b,literal⟩)
  · exact new_scope read v (CNF.mem_vars.mpr ⟨c,summary,b,literal⟩)

def pairs (f : CNF Nat) : List (Nat × Nat) :=
  let vs := f.distinctVars
  vs.flatMap fun a => vs.map (fun b => (a,b))

theorem mem_pairs {f : CNF Nat} {p : Nat × Nat} :
    p ∈ pairs f ↔ p.1 ∈ f.vars ∧ p.2 ∈ f.vars := by
  constructor
  · intro used
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp used
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    exact ⟨CNF.mem_distinctVars.mp ha,CNF.mem_distinctVars.mp hb⟩
  · rintro ⟨left,right⟩
    exact List.mem_flatMap.mpr ⟨_,CNF.mem_distinctVars.mpr left,
      List.mem_map.mpr ⟨_,CNF.mem_distinctVars.mpr right,rfl⟩⟩

def next (f : CNF Nat) : Option (CNF Nat) :=
  (pairs f).findSome? fun p => contract (f,p)

def step (f : CNF Nat) : CNF Nat := (next f).getD f

def reduce (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem next_some {f out : CNF Nat} (found : next f = some out) :
    ∃ p ∈ pairs f,contract (f,p) = some out :=
  List.exists_of_findSome?_eq_some found

theorem next_none {f : CNF Nat} (stable : next f = none) {p : Nat × Nat} (used : p ∈ pairs f) :
    contract (f,p) = none := List.findSome?_eq_none_iff.mp stable _ used

theorem step_exact (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : next f with
  | none => simp [step,h]
  | some g =>
    obtain ⟨p,_,eq⟩ := next_some h
    simpa [step,h] using contract_sat eq

theorem reduce_exact (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  have steps (n : Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact _).trans ih
  exact steps _

theorem next_decreases {f out : CNF Nat} (found : next f = some out) :
    out.distinctVars.length < f.distinctVars.length := by
  obtain ⟨p,allowed,read⟩ := next_some found
  have oldLeft := (mem_pairs.mp allowed).1
  have subset : (p.1 :: out.distinctVars) ⊆ f.distinctVars := by
    intro v used
    apply CNF.mem_distinctVars.mpr
    rcases List.mem_cons.mp used with rfl | later
    · exact oldLeft
    · exact (contract_scope read v (CNF.mem_distinctVars.mp later)).1
  have distinct : (p.1 :: out.distinctVars).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,CNF.nodup_distinctVars _⟩
    exact (contract_scope read _ (CNF.mem_distinctVars.mp h)).2.1 rfl
  have smaller := distinct.length_le_of_subset subset
  simp only [List.length_cons] at smaller
  omega

theorem reduce_stable (f : CNF Nat) : next (reduce f) = none := by
  have closes (n : Nat) (g : CNF Nat) (budget : g.distinctVars.length ≤ n) :
      next (step^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      cases h : next g with
      | none => exact h
      | some out => have less := next_decreases h; omega
    | succ n ih =>
      cases h : next g with
      | none =>
        have stays : step g = g := by simp [step,h]
        simpa only [Function.iterate_fixed stays] using h
      | some out =>
        have smaller := next_decreases h
        rw [Function.iterate_succ_apply,step,h,Option.getD_some]
        exact ih out (by omega)
  exact closes _ _ le_rfl

theorem no_boundary_pair {f : CNF Nat} {p : Nat × Nat} (stable : next f = none)
    (present : p ∈ pairs f) : 1 < (boundary (f,p)).length := by
  by_contra! small
  obtain ⟨out,yes⟩ := summary_exists (f,p) small
  have h := next_none stable present
  simp [contract,yes] at h

theorem step_width {f : CNF Nat} (wide : ∀ c ∈ f,c.length ≤ 3) :
    ∀ c ∈ step f,c.length ≤ 3 := by
  cases h : next f with
  | none => simpa [step,h] using wide
  | some out =>
    obtain ⟨p,_,hit⟩ := next_some h
    simpa [step,h] using contract_width hit wide

theorem reduce_width {f : CNF Nat} (wide : ∀ c ∈ f,c.length ≤ 3) :
    ∀ c ∈ reduce f,c.length ≤ 3 := by
  have stages (n : Nat) : ∀ c ∈ step^[n] f,c.length ≤ 3 := by
    induction n with
    | zero => exact wide
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_width ih
  exact stages _

end CanonicalResidual.PairProjection.OneBoundary
