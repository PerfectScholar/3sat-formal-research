import SupportBlindRecovery
import CslibFrontier.Logics.Propositional.CNF.Restrict

/-! Exact interface checks for dropping a bounded subformula. -/
namespace GuardedCoreProjection

open Cslib.Logic.PL LocalWitnessRepair

variable {V : Type} [DecidableEq V]

def Agree (names : List V) (left right : V → Bool) : Prop :=
  ∀ v ∈ names, left v = right v

def Extends (fix : V → Option Bool) (a : V → Bool) : Prop :=
  ∀ v b, fix v = some b → a v = b

def Projects (g : CNF V) (names : List V) (a : V → Bool) : Prop :=
  ∃ w : V → Bool, g.eval w = true ∧ Agree names w a

def interface (g h : CNF V) : List V :=
  (g.vars.dedup).filter fun v => decide (v ∈ h.vars)

theorem mem_interface (g h : CNF V) (v : V) :
    v ∈ interface g h ↔ v ∈ g.vars ∧ v ∈ h.vars := by
  simp [interface]

def modelTable (g : CNF V) : List (V → Bool) :=
  (samples g.vars.dedup).filter g.eval

theorem modelTable_bound (g : CNF V) : (modelTable g).length ≤ 2 ^ g.vars.dedup.length := by
  unfold modelTable
  rw [← samples_length]
  exact List.length_filter_le _ _

theorem table_sound (g : CNF V) {e : V → Bool} (present : e ∈ modelTable g) :
    g.eval e = true := (List.mem_filter.mp present).2

theorem table_complete (g : CNF V) (a : V → Bool) (model : g.eval a = true) :
    ∃ e ∈ modelTable g, Agree g.vars e a := by
  obtain ⟨e, he, same⟩ := samples_complete g.vars.dedup a
  refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, fun v hv => same v (by simpa using hv)⟩
  exact (CNF.eval_congr fun v hv => same v (by simpa using hv)).trans model

theorem table_empty_iff (g : CNF V) : modelTable g = [] ↔ ¬ g.Satisfiable := by
  constructor
  · rintro empty ⟨a, valid⟩
    obtain ⟨e, he, _⟩ := table_complete g a valid
    simp [empty] at he
  · intro unsat
    by_contra nonempty
    obtain ⟨e, rest, listed⟩ := List.exists_cons_of_ne_nil nonempty
    refine unsat ⟨e, table_sound g ?_⟩
    simp [listed]

def fixedAt (table : List (V → Bool)) (v : V) : Option Bool :=
  table.head?.bind fun a =>
    if table.all (fun b => b v == a v) then some (a v) else none

def assignments (table : List (V → Bool)) (names : List V) (v : V) : Option Bool :=
  if v ∈ names then fixedAt table v else none

omit [DecidableEq V] in
theorem fixedAt_sound (table : List (V → Bool)) (v : V) (b : Bool)
    (found : fixedAt table v = some b) {e : V → Bool} (member : e ∈ table) : e v = b := by
  cases table with
  | nil => simp at member
  | cons a rest =>
    change (if (a :: rest).all (fun x => x v == a v) then some (a v) else none) = some b at found
    split at found
    · rename_i all
      obtain rfl := Option.some.inj found
      exact beq_iff_eq.mp (List.all_eq_true.mp all e member)
    · contradiction

omit [DecidableEq V] in
theorem fixedAt_complete (table : List (V → Bool)) (nonempty : table ≠ []) (v : V) (b : Bool)
    (all : ∀ e ∈ table, e v = b) : fixedAt table v = some b := by
  cases table with
  | nil => contradiction
  | cons a rest =>
    have tests : (a :: rest).all (fun e => e v == a v) = true := by
      apply List.all_eq_true.mpr
      intro e he
      simp [all e he, all a (by simp)]
    change (if (a :: rest).all (fun x => x v == a v) then some (a v) else none) = some b
    rw [tests]
    exact congrArg some (all a (by simp))

theorem assignments_mem {table : List (V → Bool)} {names : List V} {v : V} {b : Bool}
    (found : assignments table names v = some b) : v ∈ names ∧ fixedAt table v = some b := by
  unfold assignments at found
  split at found
  · exact ⟨by assumption, found⟩
  · contradiction

theorem projections_extend (g : CNF V) (names : List V) (contained : names ⊆ g.vars)
    (a : V → Bool) (projected : Projects g names a) :
    Extends (assignments (modelTable g) names) a := by
  rintro v b check
  obtain ⟨mem, forced⟩ := assignments_mem check
  obtain ⟨w, model, agreesWithInput⟩ := projected
  obtain ⟨e, sample, agrees⟩ := table_complete g w model
  exact (agreesWithInput v mem).symm.trans ((agrees v (contained mem)).symm.trans
    (fixedAt_sound _ v b forced sample))

def matchOn (names : List V) (a b : V → Bool) : Bool :=
  names.all fun v => a v == b v

omit [DecidableEq V] in
theorem matchOn_iff (names : List V) (a b : V → Bool) :
    matchOn names a b = true ↔ Agree names a b := by
  simp [matchOn, Agree, List.all_eq_true]

def permits (table : List (V → Bool)) (names : List V) (a : V → Bool) : Bool :=
  names.all fun v => (fixedAt table v).elim true (fun b => a v == b)

theorem permits_iff (table : List (V → Bool)) (names : List V) (a : V → Bool) :
    permits table names a = true ↔ Extends (assignments table names) a := by
  rw [permits, List.all_eq_true]
  constructor
  · intro each v b found
    obtain ⟨mem, pin⟩ := assignments_mem found
    simpa [pin] using each v mem
  · intro ext v mem
    cases pin : fixedAt table v with
    | none => rfl
    | some b =>
      have found : assignments table names v = some b := by simp [assignments, mem, pin]
      simp [ext v b found]

/-- Check whether the projections are exactly the assignments satisfying the fixed coordinates. -/
def rectangular (table : List (V → Bool)) (names : List V) : Bool :=
  (samples names).all fun a => !permits table names a || table.any (matchOn names a)

theorem rectangular_iff (g : CNF V) (names : List V) (contained : names ⊆ g.vars) :
    rectangular (modelTable g) names = true ↔
      ∀ a, Extends (assignments (modelTable g) names) a → Projects g names a := by
  constructor
  · intro checked a ext
    obtain ⟨s, sample, same⟩ := samples_complete names a
    have allowed : permits (modelTable g) names s = true := (permits_iff _ _ _).mpr (by
      intro v b found
      exact (same v (assignments_mem found).1).trans (ext v b found))
    have existsMatch := List.all_eq_true.mp checked s sample
    simp only [allowed, Bool.not_true, Bool.false_or, List.any_eq_true] at existsMatch
    obtain ⟨e, he, reaches⟩ := existsMatch
    refine ⟨e, table_sound g he, fun v hv => ?_⟩
    exact ((matchOn_iff _ _ _).mp reaches v hv).symm.trans (same v hv)
  · intro complete
    apply List.all_eq_true.mpr
    intro a _
    cases allowed : permits (modelTable g) names a
    · rfl
    · obtain ⟨w, model, agrees⟩ := complete a ((permits_iff _ _ _).mp allowed)
      obtain ⟨e, he, same⟩ := table_complete g w model
      simp only [Bool.not_true, Bool.false_or]
      exact List.any_eq_true.mpr ⟨e, he, (matchOn_iff _ _ _).mpr
        fun v hv => (agrees v hv).symm.trans (same v (contained hv)).symm⟩

theorem exact_interface (g : CNF V) (names : List V) (contained : names ⊆ g.vars)
    (checked : rectangular (modelTable g) names = true) (a : V → Bool) :
    Projects g names a ↔ Extends (assignments (modelTable g) names) a :=
  ⟨projections_extend g names contained a, (rectangular_iff g names contained).mp checked a⟩

/-- Join a model of the core to a residual assignment agreeing on shared variables. -/
def merge (g : CNF V) (a w : V → Bool) (v : V) : Bool :=
  if v ∈ g.vars then w v else a v

theorem merge_core (g : CNF V) (a w : V → Bool) : g.eval (merge g a w) = g.eval w :=
  CNF.eval_congr fun v hv => by simp [merge, hv]

theorem merge_remainder (g h : CNF V) (a w : V → Bool)
    (same : Agree (interface g h) w a) : h.eval (merge g a w) = h.eval a := by
  apply CNF.eval_congr
  intro v hv
  by_cases occurs : v ∈ g.vars
  · simpa [merge, occurs] using same v ((mem_interface g h v).mpr ⟨occurs, hv⟩)
  · simp [merge, occurs]

/-- This is a context theorem. The core can be removed against every remainder passing the check. -/
theorem drop_core (g h : CNF V)
    (checked : rectangular (modelTable g) (interface g h) = true) :
    (h.restrictBy (assignments (modelTable g) (interface g h))).Satisfiable ↔
      (g ++ h).Satisfiable := by
  let names := interface g h
  have within : names ⊆ g.vars := fun v hv => ((mem_interface g h v).mp hv).1
  rw [CNF.satisfiable_restrictBy_iff]
  constructor
  · rintro ⟨a, fits, tailModel⟩
    obtain ⟨w, model, shared⟩ := ((exact_interface g names within checked a).mpr fits)
    refine ⟨merge g a w, ?_⟩
    simp [CNF.eval_append, merge_core, merge_remainder g h a w shared, model, tailModel]
  · rintro ⟨a, both⟩
    have values : g.eval a = true ∧ h.eval a = true := by simpa [CNF.eval_append] using both
    exact ⟨a, (exact_interface g names within checked a).mp ⟨a, values.1, fun _ _ => rfl⟩, values.2⟩

def forcingContext (names : List V) (a : V → Bool) : CNF V :=
  names.map fun v => [(v, a v)]

omit [DecidableEq V] in
theorem forcingContext_eval (names : List V) (a w : V → Bool) :
    (forcingContext names a).eval w = true ↔ Agree names w a := by
  induction names with
  | nil => simp [forcingContext, Agree]
  | cons v rest ih =>
    change CNF.eval w ([(v, a v)] :: forcingContext rest a) = true ↔ Agree (v :: rest) w a
    simp only [CNF.eval_cons, Bool.and_eq_true, ih]
    simp [Agree, Literal.eval]

omit [DecidableEq V] in
theorem forcingContext_original (g : CNF V) (names : List V) (a : V → Bool) :
    (g ++ forcingContext names a).Satisfiable ↔ Projects g names a := by
  simp only [CNF.Satisfiable, Projects, CNF.eval_append, Bool.and_eq_true, forcingContext_eval]

theorem forcingContext_relaxed (g : CNF V) (names : List V) (a : V → Bool) :
    ((forcingContext names a).restrictBy (assignments (modelTable g) names)).Satisfiable ↔
      Extends (assignments (modelTable g) names) a := by
  rw [CNF.satisfiable_restrictBy_iff]
  constructor
  · rintro ⟨w, assignmentFits, model⟩ v b found
    have agrees := (forcingContext_eval names a w).mp model v (assignments_mem found).1
    exact agrees.symm.trans (assignmentFits v b found)
  · intro h
    exact ⟨a, h, (forcingContext_eval names a a).mpr fun _ _ => rfl⟩

/-- Testing every unit context is necessary and sufficient for deleting the core with only pins. -/
theorem rectangular_iff_unit_contexts (g : CNF V) (names : List V) (contained : names ⊆ g.vars) :
    rectangular (modelTable g) names = true ↔
      ∀ a : V → Bool,
        ((forcingContext names a).restrictBy (assignments (modelTable g) names)).Satisfiable ↔
          (g ++ forcingContext names a).Satisfiable := by
  simp only [forcingContext_relaxed, forcingContext_original]
  constructor
  · intro checked a
    exact (exact_interface g names contained checked a).symm
  · intro contexts
    exact (rectangular_iff g names contained).mpr fun a => (contexts a).mp

theorem failed_has_counterexample (g : CNF V) (names : List V) (contained : names ⊆ g.vars)
    (failed : rectangular (modelTable g) names = false) :
    ∃ a : V → Bool,
      ((forcingContext names a).restrictBy (assignments (modelTable g) names)).Satisfiable ∧
        ¬ (g ++ forcingContext names a).Satisfiable := by
  classical
  have nt : ¬ ∀ a, Extends (assignments (modelTable g) names) a → Projects g names a :=
    fun all => by simpa [failed] using (rectangular_iff g names contained).mpr all
  push Not at nt
  obtain ⟨a, fits, absent⟩ := nt
  exact ⟨a, (forcingContext_relaxed g names a).mpr fits,
    fun sat => absent ((forcingContext_original g names a).mp sat)⟩

theorem check_of_fixed_interface (g : CNF V) (names : List V) (contained : names ⊆ g.vars)
    (sat : g.Satisfiable) (values : V → Bool)
    (fixed : ∀ w, g.eval w = true → ∀ v ∈ names, w v = values v) :
    rectangular (modelTable g) names = true := by
  have nonempty : modelTable g ≠ [] := fun h => ((table_empty_iff g).mp h) sat
  apply (rectangular_iff g names contained).mpr
  intro a fits
  obtain ⟨w, model⟩ := sat
  refine ⟨w, model, fun v hv => ?_⟩
  have pin : fixedAt (modelTable g) v = some (values v) :=
    fixedAt_complete _ nonempty v _ fun e he => fixed e (table_sound g he) v hv
  exact (fixed w model v hv).trans ((fits v _ (by simp [assignments, hv, pin])).symm)

end GuardedCoreProjection

#print axioms GuardedCoreProjection.rectangular_iff
#print axioms GuardedCoreProjection.drop_core
#print axioms GuardedCoreProjection.rectangular_iff_unit_contexts
#print axioms GuardedCoreProjection.failed_has_counterexample
