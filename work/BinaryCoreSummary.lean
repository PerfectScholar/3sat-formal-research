import GuardedCoreGadget
import BoundaryStates

/-! Enumerate the strongest two-CNF summary of a bounded core and test exactness. -/
namespace BinaryCoreSummary

open Cslib.Logic.PL GuardedCoreProjection LocalWitnessRepair

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
def literals (names : List V) : List (Literal V) :=
  names.flatMap fun v => [(v, false), (v, true)]

omit [DecidableEq V] in
theorem mem_literals (names : List V) (l : Literal V) : l ∈ literals names ↔ l.1 ∈ names := by
  rcases l with ⟨v, bit⟩
  cases bit <;> simp [literals, List.mem_flatMap]

omit [DecidableEq V] in
def catalog (names : List V) : CNF V :=
  [] :: ((literals names).map (fun l => [l]) ++
    (literals names).flatMap fun l => (literals names).map fun r => [l, r])

omit [DecidableEq V] in
theorem catalog_spec (names : List V) (c : Clause V) :
    c ∈ catalog names ↔ c.length ≤ 2 ∧ ∀ l ∈ c, l.1 ∈ names := by
  constructor
  · intro inCat
    simp only [catalog, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at inCat
    rcases inCat with rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, r, hr, rfl⟩
    · simp
    · simp [(mem_literals names l).mp hl]
    · simp [(mem_literals names l).mp hl, (mem_literals names r).mp hr]
  · rintro ⟨width, inside⟩
    cases c with
    | nil => simp [catalog]
    | cons l tail =>
      cases tail with
      | nil => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨l, (mem_literals _ _).mpr (inside _ (by simp)), rfl⟩))
      | cons r rest =>
        cases rest with
        | nil =>
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨l, (mem_literals _ _).mpr (inside _ (by simp)),
              List.mem_map.mpr ⟨r, (mem_literals _ _).mpr (inside _ (by simp)), rfl⟩⟩))
        | cons s rest => simp at width

omit [DecidableEq V] in
theorem catalog_length (names : List V) : (catalog names).length = 1 + 2 * names.length + 4 * names.length ^ 2 := by
  have literals_length (xs : List V) : (literals xs).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      simp [literals] at ih ⊢
      omega
  have grid (xs ys : List (Literal V)) :
      (xs.flatMap (fun l => ys.map fun r => [l, r])).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp only [catalog, List.length_cons, List.length_append, List.length_map, grid, literals_length]
  ring

omit [DecidableEq V] in
def summary (table : List (V → Bool)) (names : List V) : CNF V :=
  (catalog names).filter fun c => table.all fun a => c.eval a

omit [DecidableEq V] in
theorem summary_width (table : List (V → Bool)) (names : List V) :
    ∀ c ∈ summary table names, c.length ≤ 2 :=
  fun c hc => ((catalog_spec names c).mp (List.mem_filter.mp hc).1).1

omit [DecidableEq V] in
theorem summary_length (table : List (V → Bool)) (names : List V) :
    (summary table names).length ≤ 1 + 2 * names.length + 4 * names.length ^ 2 := by
  rw [← catalog_length]
  exact List.length_filter_le _ _

theorem catalog_table_budget (g h : CNF V) (cap : Nat) (within : g.vars.dedup.length ≤ cap) :
    (catalog (interface g h)).length * (modelTable g).length ≤ (1 + 2 * cap + 4 * cap ^ 2) * 2 ^ cap := by
  have shared : (interface g h).length ≤ cap := (List.length_filter_le _ _).trans within
  rw [catalog_length]
  apply Nat.mul_le_mul
  · exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 shared) 1)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left shared 2))
  · exact (modelTable_bound g).trans (Nat.pow_le_pow_right (by decide) within)

omit [DecidableEq V] in
theorem summary_scope (table : List (V → Bool)) (names : List V) :
    (summary table names).vars ⊆ names := by
  intro v seen
  obtain ⟨c, hc, sign, mem⟩ := CNF.mem_vars.mp seen
  exact ((catalog_spec _ _).mp (List.mem_filter.mp hc).1).2 (v, sign) mem

omit [DecidableEq V] in
private theorem eval_clause_agree (c : Clause V) (names : List V)
    (contained : ∀ l ∈ c, l.1 ∈ names) (a b : V → Bool) (agree : Agree names a b) :
    c.eval a = c.eval b := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor <;> rintro ⟨l, hl, sign⟩
  · exact ⟨l, hl, (agree _ (contained l hl)).symm.trans sign⟩
  · exact ⟨l, hl, (agree _ (contained l hl)).trans sign⟩

theorem projected_sat (g : CNF V) (names : List V) (contained : names ⊆ g.vars)
    (a : V → Bool) (projected : Projects g names a) :
    (summary (modelTable g) names).eval a = true := by
  obtain ⟨w, model, agrees⟩ := projected
  obtain ⟨b, hb, agreesW⟩ := table_complete g w model
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  obtain ⟨inCat, tests⟩ := List.mem_filter.mp hc
  have vars := ((catalog_spec _ _).mp inCat).2
  have same : Agree names a b := fun v hv => (agrees v hv).symm.trans (agreesW v (contained hv)).symm
  rw [eval_clause_agree c names vars a b same]
  exact List.all_eq_true.mp tests b hb

theorem stronger_than (g : CNF V) (names : List V) (alternative : CNF V)
    (width : ∀ c ∈ alternative, c.length ≤ 2) (inScope : alternative.vars ⊆ names)
    (valid : ∀ a, Projects g names a → alternative.eval a = true)
    (a : V → Bool) (sat : (summary (modelTable g) names).eval a = true) :
    alternative.eval a = true := by
  refine (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_
  have inCat := (catalog_spec names c).mpr ⟨width c hc, fun l hl =>
    inScope (CNF.mem_vars.mpr ⟨c, hc, l.2, by simpa using hl⟩)⟩
  have tests : (modelTable g).all (fun b => c.eval b) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    exact (CNF.eval_eq_true_iff _ _).mp (valid b ⟨b, table_sound g hb, fun _ _ => rfl⟩) c hc
  exact (CNF.eval_eq_true_iff _ _).mp sat c (List.mem_filter.mpr ⟨inCat, tests⟩)

def exactCheck (g : CNF V) (names : List V) : Bool :=
  let table := modelTable g
  let binary := summary table names
  (samples names).all fun a => !(binary.eval a) || table.any (matchOn names a)

theorem exactCheck_iff (g : CNF V) (names : List V) (contained : names ⊆ g.vars) :
    exactCheck g names = true ↔
      ∀ a, (summary (modelTable g) names).eval a = true ↔ Projects g names a := by
  constructor
  · intro checks a
    refine ⟨fun accepts => ?_, projected_sat g names contained a⟩
    obtain ⟨b, hb, same⟩ := samples_complete names a
    have valueB : (summary (modelTable g) names).eval b = true :=
      (CNF.eval_congr fun v hv => same v (summary_scope _ _ hv)).trans accepts
    have row := List.all_eq_true.mp checks b hb
    simp only [valueB, Bool.not_true, Bool.false_or, List.any_eq_true] at row
    obtain ⟨w, hw, found⟩ := row
    exact ⟨w, table_sound g hw, fun v hv =>
      ((matchOn_iff _ _ _).mp found v hv).symm.trans (same v hv)⟩
  · intro correct
    apply List.all_eq_true.mpr
    intro a _
    cases accepts : (summary (modelTable g) names).eval a
    · rfl
    · obtain ⟨w, hw, agrees⟩ := (correct a).mp accepts
      obtain ⟨b, hb, same⟩ := table_complete g w hw
      simp only [Bool.not_true, Bool.false_or]
      exact List.any_eq_true.mpr ⟨b, hb, (matchOn_iff _ _ _).mpr fun v hv =>
        (agrees v hv).symm.trans (same v (contained hv)).symm⟩

theorem failed_witness (g : CNF V) (names : List V) (contained : names ⊆ g.vars)
    (failed : exactCheck g names = false) :
    ∃ a, (summary (modelTable g) names).eval a = true ∧ ¬ Projects g names a := by
  classical
  have missing : ¬ ∀ a, (summary (modelTable g) names).eval a = true → Projects g names a := by
    intro all
    have holds := (exactCheck_iff g names contained).mpr
      (fun a => ⟨all a, projected_sat g names contained a⟩)
    simp [failed] at holds
  push Not at missing
  exact missing

/-- An exact binary summary can replace the core in every remainder sharing just these names. -/
theorem replace (g h : CNF V) (passed : exactCheck g (interface g h) = true) :
    (summary (modelTable g) (interface g h) ++ h).Satisfiable ↔ (g ++ h).Satisfiable := by
  let names := interface g h
  have exactOn := (exactCheck_iff g names (fun _ hv => ((mem_interface _ _ _).mp hv).1)).mp passed
  constructor
  · rintro ⟨a, checked⟩
    obtain ⟨found, rest⟩ : (summary (modelTable g) names).eval a = true ∧ h.eval a = true := by
      simpa only [CNF.eval_append, Bool.and_eq_true] using checked
    obtain ⟨w, model, agrees⟩ := (exactOn a).mp found
    exact ⟨merge g a w, by simp [merge_core, merge_remainder g h a w agrees, model, rest]⟩
  · rintro ⟨a, checked⟩
    obtain ⟨model, rest⟩ : g.eval a = true ∧ h.eval a = true := by
      simpa only [CNF.eval_append, Bool.and_eq_true] using checked
    refine ⟨a, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    exact ⟨(exactOn a).mpr ⟨a, model, fun _ _ => rfl⟩, rest⟩

end BinaryCoreSummary

#print axioms BinaryCoreSummary.summary_length
#print axioms BinaryCoreSummary.catalog_table_budget
#print axioms BinaryCoreSummary.stronger_than
#print axioms BinaryCoreSummary.exactCheck_iff
#print axioms BinaryCoreSummary.failed_witness
#print axioms BinaryCoreSummary.replace
