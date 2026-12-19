import DirectNormalizedGeometry
import ResidualChoiceBundleAnchorCapacityNative
import ResidualAffineCertificateNative

namespace CanonicalResidual.Coverage.FourColumnStar

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal
open ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit.BundleSelection

set_option maxRecDepth 2400

/-- Three three-option rows. Row zero conflicts with each leaf on exactly the
three corresponding options. The leaves do not conflict with one another. -/
def core : CNF Nat := ChoiceHelly.forbidColors 0 1 false ++ ChoiceHelly.forbidColors 0 2 false
def rows : CNF Nat := (List.range 3).map ChoiceHelly.row
def formula : CNF Nat := core ++ rows

theorem dimensions : formula.numVars = 9 ∧ rows.length = 3 ∧ core.length = 6 := by decide +kernel

theorem fixed : ChoiceLearning.Fixed 1 formula := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    have b : formula.all (fun t => decide (t.length ≤ 3)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp b r hr)
  · decide +kernel
  · decide +native

theorem saturated_id : ChoiceLearning.saturate 1 formula = formula := by
  unfold ChoiceLearning.saturate
  generalize SignedLearning.fuel formula = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed.2.2]

theorem prepared_id : ChoiceLearning.prepareThree 1 formula = formula := by
  unfold ChoiceLearning.prepareThree
  rw [if_pos ((PairLearning.widthCheck_iff formula).mpr fixed.1),saturated_id]

def table : CNF Nat := (ChoiceLearning.context formula).1
def active : CNF Nat := PinnedChoices.trim table [] (ChoiceLearning.context formula).2

theorem unresolved_368 : ChoiceRelaxation.solve 1 formula = none := by
  rw [ChoiceRelaxation.solve,PinnedMatching.solveWith,saturated_id]
  have hit : PinnedMatching.probeWith ChoiceRelaxation.preferred formula [] = none := by
    decide +native
  rw [hit]
  rfl

theorem all_live : active = rows := by decide +native

/-- Counts mismatches in the whole live cross-row table, not only selected pairs. -/
theorem three_exceptions : (ChoiceRelaxation.exceptions table
    (ChoiceMatching.tags table (ChoicePair.options active.zipIdx))).length = 3 := by
  rw [all_live]
  decide +native

def rawGraph : Instance Vertex :=
  ((List.range 3).map fun r => (List.range 3).map (r,·),
    (List.range 3).flatMap fun c => [((0,c),(1,c)),((0,c),(2,c))])

theorem original_graph : directGraph formula = rawGraph := by decide +native

def input : Input := DirectRecognition.tagged rawGraph

theorem direct_input : DirectRecognition.recognize (directGraph formula) = some input := by
  rw [original_graph]
  decide +kernel

theorem same_and_shape : input.1 = directGraph formula ∧ Shape input :=
  DirectRecognition.recognized_shape direct_input

theorem bundle_entry : wellGrouped input = true := by decide +kernel

def familyInput : Family := family input
def boards : List PairClosure.Board := PairClosure.prepare familyInput

/-- Ordinary support has no empty menu in the direct #369 representation. -/
theorem support_passes : (Support.normalize familyInput).all (fun a => !a.2.isEmpty) = true := by
  decide +kernel

theorem pair_passes : boards.all PairClosure.passes = true := by decide +native

theorem anchor_not_rejected : boards.any PairClosure.Anchor.reject = false := by decide +native

/-- The compiled affine checker is applied to the original CNF, not to labels. -/
theorem affine_not_rejected : AffineCertificate.rejects formula = false := by decide +native

theorem not_four_columns :
    ((Support.normalize familyInput).all (fun a => !a.2.isEmpty) = true ∧
      boards.all PairClosure.passes = true) ∧
    boards.any PairClosure.Anchor.reject = false ∧
    AffineCertificate.rejects formula = false ∧
    (ChoiceRelaxation.exceptions table
      (ChoiceMatching.tags table (ChoicePair.options active.zipIdx))).length ≠ 1 :=
  ⟨⟨support_passes,pair_passes⟩,anchor_not_rejected,affine_not_rejected,
    by rw [three_exceptions]; decide⟩

theorem k33_direct_bundle_entry_not_applicable :
    DirectRecognition.recognize (directGraph K33.formula) = none := by
  exact (DirectRecognition.none_iff _).mpr K33.escape.2.2

end CanonicalResidual.Coverage.FourColumnStar

#print axioms CanonicalResidual.Coverage.FourColumnStar.fixed
#print axioms CanonicalResidual.Coverage.FourColumnStar.unresolved_368
#print axioms CanonicalResidual.Coverage.FourColumnStar.same_and_shape
#print axioms CanonicalResidual.Coverage.FourColumnStar.not_four_columns
