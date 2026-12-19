import ResidualPhaseRelativeBorderPortChainMixedClosureNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ScopeConjunction

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

def check (c : Constraint Table Nat) (word : List Bool) (d : Constraint Table Nat) : Bool :=
  if d.scope.all c.scope.contains then d.eval Table.sem (SAT.assignment (nameFormula c.scope) word) else true

def stays (f : Tables) (c : Constraint Table Nat) (word : List Bool) : Bool :=
  f.all (check c word)

def refineTable (f : Tables) (c : Constraint Table Nat) : Constraint Table Nat :=
  ⟨⟨c.rel.arity,c.rel.rows.filter (stays f c)⟩,c.scope⟩

def refineTables (f : Tables) : Tables := f.map (refineTable f)

theorem check_scope (c d : Constraint Table Nat) (word : List Bool) (inside : d.scope ⊆ c.scope) :
    check c word d=d.eval Table.sem (SAT.assignment (nameFormula c.scope) word) := by
  have h : d.scope.all c.scope.contains=true := List.all_eq_true.mpr fun v hv =>
    List.contains_iff_mem.mpr (inside hv)
  simp only [check,h,ite_true]

theorem check_model {f : Tables} {a : Nat → Bool} (model : f.eval Table.sem a=true)
    (c : Constraint Table Nat) {d : Constraint Table Nat} (used : d∈f) :
    check c (c.scope.map a) d=true := by
  unfold check
  split
  · rename_i shared
    have aligns (v : Nat) (hv : v∈d.scope) :
        SAT.assignment (nameFormula c.scope) (c.scope.map a) v=a v := by
      have live : v∈c.scope := List.contains_iff_mem.mp (List.all_eq_true.mp shared v hv)
      have name := SAT.assignment_vars_map (nameFormula c.scope) a (v := v)
        (by simpa only [nameFormula_vars] using live)
      simpa only [nameFormula_vars] using name
    exact (Constraint.eval_congr (sem := Table.sem) aligns).trans (List.all_eq_true.mp model d used)
  · rfl

theorem refine_below (f : Tables) : MixedClosure.Below (refineTables f) f := by
  unfold refineTables
  generalize f=whole
  have step (qs : Tables) : MixedClosure.Below (qs.map (refineTable whole)) qs := by
    induction qs with
    | nil => exact List.Forall₂.nil
    | cons _ _ ih => exact List.Forall₂.cons ⟨rfl,rfl,List.filter_sublist⟩ ih
  exact step _

theorem refine_exact {f : Tables} (formed : ∀ c∈f, c.rel.wellFormed=true) (a : Nat → Bool) :
    (refineTables f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
  constructor
  · intro model
    apply List.all_eq_true.mpr
    intro c hc
    have hit := (Table.sem_eq_true.mp (List.all_eq_true.mp model _ (List.mem_map_of_mem hc))).2
    exact Table.sem_eq_true.mpr ⟨formed c hc,(List.mem_filter.mp hit).1⟩
  · intro model
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨d,used,rfl⟩ := List.mem_map.mp hc
    refine Table.sem_eq_true.mpr ⟨?_,List.mem_filter.mpr
      ⟨(Table.sem_eq_true.mp (List.all_eq_true.mp model d used)).2,?_⟩⟩
    · apply Table.wellFormed_eq_true.mpr
      intro w hw
      exact Table.wellFormed_eq_true.mp (formed d used) w (List.mem_filter.mp hw).1
    · exact List.all_eq_true.mpr fun q hq => check_model model d hq

def prepared (f : Tables) : Tables := MixedClosure.close (refineTables f)

def decideTables (f : Tables) : Option Bool := MixedClosure.inspect (prepared f)

theorem decideTables_sound {f : Tables} (formed : ∀ c∈f, c.rel.wellFormed=true)
    (width : ∀ c∈f, c.scope.length≤3) {b : Bool} (answer : decideTables f=some b) :
    b=true ↔ f.Satisfiable Table.sem := by
  have sub := refine_below f
  have readyWidth := MixedClosure.below_width (MixedClosure.close_below (refineTables f))
    (MixedClosure.below_width sub width)
  exact (MixedClosure.inspect_sound readyWidth answer).trans
    (exists_congr fun a => (MixedClosure.close_exact (MixedClosure.below_formed sub formed) a).trans
      (refine_exact formed a))

def solve (net : Network) : Option Bool :=
  if narrow net then
    match decideTables (BinaryExact.unlifted net) with
    | some b => some b
    | none => MixedClosure.solve net
  else none

private theorem unlifted_shape {net : Network} (thin : narrow net=true) :
    ∀ c∈BinaryExact.unlifted net, c.rel.wellFormed=true ∧ c.scope.length≤3 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨gs,used,rfl⟩ := List.mem_map.mp hd
  have width := (narrow_iff net).mp thin gs used
  exact ⟨Support.reduce_formed width,(Support.reduce_scope _).length_le.trans width⟩

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) : b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    cases head : decideTables (BinaryExact.unlifted net) with
    | none => exact MixedClosure.solve_sound (by simpa [head] using answer)
    | some proposed =>
      have result : decideTables (BinaryExact.unlifted net)=some b :=
        head.trans (by simpa [head] using answer)
      exact (decideTables_sound (fun _ hc => (unlifted_shape thin _ hc).1)
        (fun _ hc => (unlifted_shape thin _ hc).2) result).trans (BinaryExact.unlifted_exact thin)
  · simp at answer

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ScopeConjunction
