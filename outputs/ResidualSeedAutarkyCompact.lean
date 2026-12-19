import AutarkyEncoding

namespace CanonicalResidual.SeedAutarky.Compact

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (Autarky rail rail_injective)

abbrev Lit := Literal Nat

def selected (l : Lit) : Lit := (rail l,true)

def mutex (v : Nat) : Clause Nat := [(rail (v,true),false),(rail (v,false),false)]

/-- Selecting the opposite of this source literal requires a different literal in its clause. -/
def demand (r : Clause Nat) (l : Lit) : Clause Nat :=
  (rail l.negate,false) :: (r.filter (· != l)).map selected

def obligations (r : Clause Nat) : CNF Nat := r.map (demand r)

/-- The all-unselected model is allowed. Each nonempty request will pin one rail separately. -/
def compile (f : CNF Nat) : CNF Nat :=
  f.distinctVars.map mutex ++ f.flatMap obligations

theorem mutex_eval (c : Nat → Bool) (v : Nat) :
    (mutex v).eval c = true ↔ ¬ (c (rail (v,true)) = true ∧ c (rail (v,false)) = true) := by
  cases pos : c (rail (v,true)) <;> cases neg : c (rail (v,false)) <;>
    simp [mutex,Clause.eval_cons,Clause.eval_nil,Literal.eval,pos,neg]

theorem demand_eval (c : Nat → Bool) (r : Clause Nat) (l : Lit) :
    (demand r l).eval c = true ↔ c (rail l.negate) = true →
      ∃ w ∈ r, w ≠ l ∧ c (rail w) = true := by
  rw [demand,Clause.eval_cons]
  have body : Clause.eval c ((r.filter (· != l)).map selected) = true ↔
      ∃ w ∈ r, w ≠ l ∧ c (rail w) = true := by
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨u,hu,hit⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
      exact ⟨w,(List.mem_filter.mp hw).1,by simpa using (List.mem_filter.mp hw).2,hit⟩
    · rintro ⟨w,hw,different,hit⟩
      exact ⟨selected w,List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,by simp [different]⟩,rfl⟩,hit⟩
  cases h : c (rail l.negate) <;> simp [Literal.eval,h,body]

theorem compile_eval (f : CNF Nat) (c : Nat → Bool) :
    (compile f).eval c = true ↔
      (∀ v ∈ f.vars, ¬ (c (rail (v,true)) = true ∧ c (rail (v,false)) = true)) ∧
      (∀ r ∈ f, ∀ l ∈ r, c (rail l.negate) = true →
        ∃ w ∈ r, w ≠ l ∧ c (rail w) = true) := by
  simp only [compile,CNF.eval_append,Bool.and_eq_true,CNF.eval_map_eq_true_iff,
    CNF.mem_distinctVars,mutex_eval]
  rw [CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨safe,rows⟩
    exact ⟨safe,fun r hr l hl =>
      (demand_eval c r l).mp (rows _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem hl⟩))⟩
  · rintro ⟨safe,rows⟩
    refine ⟨safe,fun q hq => ?_⟩
    obtain ⟨r,hr,inside⟩ := List.mem_flatMap.mp hq
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inside
    exact (demand_eval c r l).mpr (rows r hr l hl)

theorem compile_width {f : CNF Nat} {n : Nat} (width : ∀ r ∈ f, r.length ≤ n)
    {q : Clause Nat} (present : q ∈ compile f) : q.length ≤ max 2 n := by
  rcases List.mem_append.mp present with simple | rules
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp simple
    exact le_max_left 2 n
  · obtain ⟨r,hr,inside⟩ := List.mem_flatMap.mp rules
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inside
    have fewer : (r.filter (· != l)).length < r.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨l,hl,by simp⟩
    simpa only [demand,List.length_cons,List.length_map] using
      (Nat.succ_le_of_lt fewer).trans ((width r hr).trans (le_max_right 2 n))

def decoded (f : CNF Nat) (c : Nat → Bool) : Finset Nat :=
  f.vars.toFinset.filter (fun v => c (rail (v,true)) = true ∨ c (rail (v,false)) = true)

def value (c : Nat → Bool) (v : Nat) : Bool := c (rail (v,true))

theorem decoded_live (f : CNF Nat) (c : Nat → Bool) : decoded f c ⊆ f.vars.toFinset :=
  Finset.filter_subset _ _

theorem decoded_mark {f : CNF Nat} {c : Nat → Bool} (model : (compile f).eval c = true)
    {l : Lit} (live : l.1 ∈ f.vars) (hit : c (rail l) = true) :
    l.1 ∈ decoded f c ∧ value c l.1 = l.2 := by
  obtain ⟨mutex_ok,_⟩ := (compile_eval f c).mp model
  rcases l with ⟨v,b⟩
  cases b
  · refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr live,Or.inr hit⟩,?_⟩
    exact Bool.eq_false_iff.mpr (fun wrongly => mutex_ok v live ⟨wrongly,hit⟩)
  · exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr live,Or.inl hit⟩,hit⟩

theorem decode_autarky {f : CNF Nat} {c : Nat → Bool} (model : (compile f).eval c = true) :
    Autarky f (decoded f c) (value c) := by
  obtain ⟨_,rules⟩ := (compile_eval f c).mp model
  intro r hr
  rintro ⟨l,hl,assigned⟩
  have any := (Finset.mem_filter.mp assigned).2
  have pays : c (rail l) = true ∨ c (rail l.negate) = true := by
    rcases l with ⟨v,b⟩
    cases b
    · exact any.symm
    · exact any
  obtain ⟨w,hw,hit⟩ : ∃ w ∈ r, c (rail w) = true := by
    rcases pays with direct | opposite
    · exact ⟨l,hl,direct⟩
    · obtain ⟨w,hw,_,selectedHere⟩ := rules r hr l hl opposite
      exact ⟨w,hw,selectedHere⟩
  have live := CNF.mem_vars.mpr ⟨r,hr,w.2,hw⟩
  exact ⟨w,hw,decoded_mark model live hit⟩

theorem encode_autarky {f : CNF Nat} {d : Finset Nat} {a : Nat → Bool} (safe : Autarky f d a) :
    ∃ c : Nat → Bool, (compile f).eval c = true ∧
      ∀ l : Lit, c (rail l) = true ↔ l.1 ∈ d ∧ a l.1 = l.2 := by
  classical
  let bits (l : Lit) : Bool := decide (l.1 ∈ d) && (a l.1 == l.2)
  let c := Function.extend rail bits (fun _ => false)
  have same : c ∘ rail = bits := Function.extend_comp rail_injective _ _
  have marks (l : Lit) : c (rail l) = true ↔ l.1 ∈ d ∧ a l.1 = l.2 := by
    change (c ∘ rail) l = true ↔ _
    rw [same]
    simp [bits]
  refine ⟨c,(compile_eval f c).mpr ⟨?_,?_⟩,marks⟩
  · intro v _ both
    exact Bool.false_ne_true (((marks (v,false)).mp both.2).2.symm.trans
      ((marks (v,true)).mp both.1).2)
  · intro r hr l hl active
    have trigger := (marks l.negate).mp active
    obtain ⟨w,hw,assigned,yes⟩ := safe r hr ⟨l,hl,trigger.1⟩
    have different : w ≠ l := by
      intro eq
      subst w
      have wrong := trigger.2.symm.trans yes
      rcases l with ⟨v,b⟩
      cases b <;> contradiction
    exact ⟨w,hw,different,(marks w).mpr ⟨assigned,yes⟩⟩

#print axioms compile_eval
#print axioms compile_width
#print axioms decode_autarky
#print axioms encode_autarky

end CanonicalResidual.SeedAutarky.Compact
