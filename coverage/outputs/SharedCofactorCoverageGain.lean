import SharedCofactorCompaction

/-! Same-input replay against the unchanged #374 direct-graph entry. -/
namespace CanonicalResidual.Coverage.SharedCofactorFold.CoverageGain

open Cslib.Logic.PL Cslib.Complexity SemanticSupport ProjectionWidth
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ThreeGroupsOneException (Formula)
open DirectRecognition (adjacentB)

set_option maxRecDepth 6000

abbrev cap : Nat := 0

def old (f : Formula) : Option Bool :=
  DirectRecognition.normalizedSolve cap f

/-- Normalize the input, find and compact one fold, and call exactly the
same entry as the baseline. The entry itself re-normalizes its input. -/
def improved (f : Formula) : Option Bool :=
  (Compaction.run (ChoiceLearning.prepareThree 1 f)).bind (DirectRecognition.normalizedSolve cap)

theorem compact_projection {f g : Formula} (hit : Compaction.run f = some g) :
    ∃ x, (∀ a, g.eval a = true ↔
      ∃ w : Nat → Bool, (∀ v, v ≠ x → w v = a v) ∧ f.eval w = true) ∧
      (∀ r ∈ g, r.length ≤ 3) := by
  cases chosen : Search.pick f with
  | none => simp [Compaction.run, chosen] at hit
  | some x =>
    have eq : Compaction.compact (Search.recovered (f,x)) = g := by
      simpa [Compaction.run, chosen] using hit
    subst g
    have raw : Search.run f = some (x,folded (Search.recovered (f,x))) := by
      simp [Search.run, chosen]
    have cert := Search.joint raw
    refine ⟨x, fun a => ?_, fun r mem => ?_⟩
    · exact by rw [Compaction.compact_eval]; exact cert.1 a
    · apply cert.2.2.2 r
      have sub : List.Sublist (Compaction.compact (Search.recovered (f,x))) (folded (Search.recovered (f,x))) := by
        unfold Compaction.compact Compaction.tailRows folded
        rw [List.append_assoc]
        exact List.Sublist.append (List.Sublist.refl _) List.filter_sublist
      exact sub.subset mem

theorem improved_sound {f : Formula} {b : Bool} (hit : improved f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  rcases cmp : Compaction.run (ChoiceLearning.prepareThree 1 f) with _ | g
  · simp [improved, cmp] at hit
  have out : DirectRecognition.normalizedSolve cap g = some b := by
    simpa [improved, cmp] using hit
  obtain ⟨x, project, width⟩ := compact_projection cmp
  rw [DirectRecognition.normalized_sound out, ← ChoiceLearning.prepareThree_exact 1 f]
  refine Iff.trans (b := g.Satisfiable) ?_ ?_
  · change ((∀ r ∈ g, r.length ≤ 3) ∧ g.Satisfiable) ↔ g.Satisfiable
    exact and_iff_right width
  · constructor
    · rintro ⟨a, yes⟩
      obtain ⟨w, _, hw⟩ := (project a).mp yes
      exact ⟨w, hw⟩
    · rintro ⟨w, yes⟩
      exact ⟨w, (project w).mpr ⟨w, fun _ _ => rfl, yes⟩⟩

private def pivotPath : Fin 4 → Vertex := ![(4,0),(6,0),(5,0),(7,0)]

private theorem pivotPath_injective : Function.Injective pivotPath := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The four pivot slots already forbid any direct admissible labeling,
regardless of the deficit cap. -/
theorem old_shape_impossible :
    ¬ ∃ labels : Labels, Shape (directGraph SearchFixture.formula, labels) := by
  rw [SearchFixture.actual_direct_graph]
  rintro ⟨labels, shape⟩
  let g := graphWith SearchFixture.signedTable SearchFixture.rows
  have ab : adjacentB g (pivotPath 0) (pivotPath 1) = true := by decide +kernel
  have bc : adjacentB g (pivotPath 1) (pivotPath 2) = true := by decide +kernel
  have cd : adjacentB g (pivotPath 2) (pivotPath 3) = true := by decide +kernel
  exact DirectShape.no_four_vertex_path shape pivotPath pivotPath_injective
    (DirectRecognition.adjacentB_exact.mp ab) (DirectRecognition.adjacentB_exact.mp bc)
    (DirectRecognition.adjacentB_exact.mp cd)

private theorem fixture_base_live : DirectRecognition.blockedBase SearchFixture.formula = false := by
  apply Bool.eq_false_iff.mpr
  intro blocked
  apply (DirectRecognition.base_blocked_iff _).mp blocked
  refine ⟨fun _ => false, ?_⟩
  decide +kernel

theorem fixture_old_none : old SearchFixture.formula = none := by
  have report := (DirectRecognition.none_iff _).mpr old_shape_impossible
  simp [old, DirectRecognition.normalizedSolve, SearchFixture.normalized_id,
    DirectRecognition.solve, fixture_base_live, report]

section
attribute [local irreducible] DirectRecognition.normalizedSolve ChoiceLearning.prepareThree Compaction.run

theorem fixture_improved_true : improved SearchFixture.formula = some true := by
  unfold improved
  rw [SearchFixture.normalized_id, Compaction.fixture_compacts, Option.bind_some,
    FourColumnDisjointExceptions.four_row_core_answers]
end

theorem fixture_sat : SearchFixture.formula ∈ ThreeSAT :=
  (improved_sound fixture_improved_true).mp rfl

theorem exists_coverage_gain : ∃ (f : Formula) (b : Bool),
    ChoiceLearning.Fixed 1 f ∧ ChoiceRelaxation.solve 1 f = none ∧
    old f = none ∧ improved f = some b ∧ (b = true ↔ f ∈ ThreeSAT) :=
  ⟨SearchFixture.formula, true, SearchFixture.fixed_366, SearchFixture.actual_368,
    fixture_old_none, fixture_improved_true, improved_sound fixture_improved_true⟩

end CanonicalResidual.Coverage.SharedCofactorFold.CoverageGain

#print axioms CanonicalResidual.Coverage.SharedCofactorFold.CoverageGain.exists_coverage_gain

