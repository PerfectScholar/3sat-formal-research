import BinaryCoreSummary

/-! A failed binary summary also excludes representations with existential variables. -/
namespace BinaryCoreSummary

open Cslib.Logic.PL GuardedCoreProjection BoundaryStates

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem row_majority (l r : Literal V) :
    MajorityClosed (fun a => Clause.eval a [l, r] = true) := by
  have agrees (a : V → Bool) :
      TwoCNF [(l, r)] a ↔ Clause.eval a [l, r] = true := by
    simp [TwoCNF, Clause.eval_cons, Literal.eval]
  intro a b c hA hB hC
  exact (agrees _).mp (twoCNFMajorityClosed [(l, r)] a b c
    ((agrees _).mpr hA) ((agrees _).mpr hB) ((agrees _).mpr hC))

omit [DecidableEq V] in
theorem widthTwo_majority (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 2) :
    MajorityClosed (fun a => f.eval a = true) := by
  intro a b c validA validB validC
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro row selected
  have small := width row selected
  have aYes := (CNF.eval_eq_true_iff _ _).mp validA row selected
  have bYes := (CNF.eval_eq_true_iff _ _).mp validB row selected
  have cYes := (CNF.eval_eq_true_iff _ _).mp validC row selected
  rcases row with _ | ⟨l, _ | ⟨r, _ | ⟨s, rest⟩⟩⟩
  · simp at aYes
  · have twice (x : V → Bool) : Clause.eval x [l, l] = Clause.eval x [l] := by
      simp [Clause.eval_cons]
    rw [← twice]
    exact row_majority l l a b c ((twice a).trans aYes) ((twice b).trans bYes) ((twice c).trans cYes)
  · exact row_majority l r a b c aYes bYes cYes
  · simp at small

omit [DecidableEq V] in
theorem projected_majority (f : CNF V) (names : List V) (width : ∀ c ∈ f, c.length ≤ 2) :
    MajorityClosed (Projects f names) := by
  rintro a b c ⟨x, mx, ax⟩ ⟨y, my, by'⟩ ⟨z, mz, cz⟩
  refine ⟨fun v => majority (x v) (y v) (z v), widthTwo_majority f width x y z mx my mz, ?_⟩
  intro v hv
  simp [ax v hv, by' v hv, cz v hv]

omit [DecidableEq V] in
private theorem blocked (q : List (Binding V)) (a : V → Bool) :
    Clause.eval a (q.map fun l => (l.1, !l.2)) = false ↔ Fits a q := by
  simp [Clause.eval, List.any_map, Function.comp_def, Literal.eval, List.any_eq_false, Fits]

theorem exact_if_majority (g : CNF V) (names : List V) (contained : names ⊆ g.vars)
    (closed : MajorityClosed (Projects g names)) : exactCheck g names = true := by
  apply (exactCheck_iff g names contained).mpr
  intro a
  refine ⟨fun sat => ?_, projected_sat g names contained a⟩
  let target : List (Binding V) := names.map fun v => (v, a v)
  have targets (l : Binding V) (inTarget : l ∈ target) : l.1 ∈ names ∧ a l.1 = l.2 := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp inTarget
    exact ⟨hv, rfl⟩
  have tests : PairTests (Projects g names) target := by
    intro check width inside
    classical
    by_contra unavailable
    let clause : Clause V := check.map fun l => (l.1, !l.2)
    have inCat : clause ∈ catalog names := (catalog_spec names clause).mpr ⟨by simpa [clause] using width,
      by
        intro l hl
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
        exact (targets b (inside b hb)).1⟩
    have holds : (modelTable g).all (fun b => clause.eval b) = true := by
      apply List.all_eq_true.mpr
      intro b present
      cases h : clause.eval b
      · exact (unavailable ⟨b, ⟨b, table_sound g present, fun _ _ => rfl⟩,
          (blocked check b).mp h⟩).elim
      · rfl
    have accepts := (CNF.eval_eq_true_iff _ _).mp sat clause (List.mem_filter.mpr ⟨inCat, holds⟩)
    have rejects := (blocked check a).mpr (fun l hl => (targets l (inside l hl)).2)
    change clause.eval a = false at rejects
    rw [rejects] at accepts
    contradiction
  obtain ⟨b, ⟨w, model, matchesTarget⟩, fits⟩ := extendFromPairTests _ closed target tests
  exact ⟨w, model, fun v hv =>
    (matchesTarget v hv).trans (fits (v, a v) (List.mem_map.mpr ⟨v, hv, rfl⟩))⟩

theorem exact_iff_majority (g : CNF V) (names : List V) (contained : names ⊆ g.vars) :
    exactCheck g names = true ↔ MajorityClosed (Projects g names) := by
  constructor
  · intro checked a b c pa pb pc
    have meaning := (exactCheck_iff g names contained).mp checked
    exact (meaning _).mp (widthTwo_majority _ (summary_width _ _) a b c
      ((meaning _).mpr pa) ((meaning _).mpr pb) ((meaning _).mpr pc))
  · exact exact_if_majority g names contained

/-- Auxiliary variables do not increase what can be expressed by exact 2-CNF projection. -/
theorem failed_no_twoCNF_projection (g : CNF V) (names : List V) (contained : names ⊆ g.vars)
    (fails : exactCheck g names = false) (alternative : CNF V)
    (width : ∀ c ∈ alternative, c.length ≤ 2) :
    ¬ ∀ a, Projects alternative names a ↔ Projects g names a := by
  intro means
  have closed : MajorityClosed (Projects g names) := by
    intro a b c pa pb pc
    exact (means _).mp (projected_majority alternative names width a b c
      ((means _).mpr pa) ((means _).mpr pb) ((means _).mpr pc))
  have passed := exact_if_majority g names contained closed
  simp [fails] at passed

theorem pins_binary_summary_passes :
    exactCheck DistinctSupportPins.pins DistinctSupportPins.pins.vars.dedup = true := by
  apply exact_if_majority _ _ (fun _ mem => List.mem_dedup.mp mem)
  have means (a : Fin 8 → Bool) : Projects gadgetTwoCNF DistinctSupportPins.pins.vars.dedup a ↔
      Projects DistinctSupportPins.pins DistinctSupportPins.pins.vars.dedup a := by
    simp [Projects, gadget_two_exact]
  intro a b c pa pb pc
  exact (means _).mp (projected_majority gadgetTwoCNF _ gadget_two_width a b c
    ((means _).mpr pa) ((means _).mpr pb) ((means _).mpr pc))

def ternaryOr : CNF Nat := [[(0, true), (1, true), (2, true)]]

theorem ternaryOr_binary_fails : exactCheck ternaryOr [0, 1, 2] = false := by decide

theorem ternaryOr_no_twoCNF_projection (alternative : CNF Nat)
    (width : ∀ c ∈ alternative, c.length ≤ 2) :
    ¬ ∀ a, Projects alternative [0, 1, 2] a ↔ Projects ternaryOr [0, 1, 2] a :=
  failed_no_twoCNF_projection ternaryOr [0, 1, 2] (fun _ here => here)
    ternaryOr_binary_fails alternative width

end BinaryCoreSummary

#print axioms BinaryCoreSummary.exact_iff_majority
#print axioms BinaryCoreSummary.failed_no_twoCNF_projection
#print axioms BinaryCoreSummary.pins_binary_summary_passes
#print axioms BinaryCoreSummary.ternaryOr_binary_fails
#print axioms BinaryCoreSummary.ternaryOr_no_twoCNF_projection
