import BoundaryPeel
import CoverageBoxV2RelayContrast

namespace CanonicalResidual.Coverage.CoverageBoxV2

open Cslib.Logic.PL SemanticSupport ProjectionWidth
open BoundaryPeel (Smaller rank)
open ThreeGroupsOneException (Formula)

/-- Minimize the number of active names, then the number of clauses. -/
def MinimalOutside (maxCap : Nat) (f : Formula) : Prop :=
  Outside maxCap f ∧ ∀ g, Smaller g f → ¬ Outside maxCap g

theorem exists_minimal_outside {maxCap : Nat} (nonempty : ∃ f, Outside maxCap f) :
    ∃ f, MinimalOutside maxCap f :=
  BoundaryPeel.exists_minimal (Outside maxCap) nonempty

theorem exists_minimal_audit_outside : ∃ f, MinimalOutside auditCap f :=
  exists_minimal_outside exists_outside

/-- A fixed residual either was answered before the box or is covered by it. -/
def Reached (maxCap : Nat) (f : Formula) : Prop :=
  (∃ b, ChoiceRelaxation.solve 1 f = some b) ∨ Inside maxCap f

theorem smaller_fixed_reached {maxCap : Nat} {f g : Formula}
    (m : MinimalOutside maxCap f) (less : Smaller g f)
    (fixed : ChoiceLearning.Fixed 1 g) : Reached maxCap g := by
  cases report : ChoiceRelaxation.solve 1 g with
  | some b => exact Or.inl ⟨b, report⟩
  | none =>
    exact Or.inr (Classical.byContradiction fun missed => m.2 g less ⟨⟨fixed, report⟩, missed⟩)

theorem normalized_side_reached {maxCap : Nat} {f g : Formula} {v : Nat}
    (m : MinimalOutside maxCap f)
    (sub : g.vars.toFinset ⊆ f.vars.toFinset.erase v) (live : v ∈ f.vars) :
    Reached maxCap (ChoiceLearning.prepareThree 1 g) :=
  smaller_fixed_reached m (BoundaryPeel.normalized_smaller sub live)
    (ChoiceLearning.prepareThree_fixed 1 g)

theorem pin_reached {maxCap : Nat} {f : Formula} {v : Nat}
    (m : MinimalOutside maxCap f) (live : v ∈ f.vars) (b : Bool) :
    Reached maxCap (ChoiceLearning.prepareThree 1 (f.restrict v b)) :=
  smaller_fixed_reached m (BoundaryPeel.pin_smaller f v b live)
    (ChoiceLearning.prepareThree_fixed 1 _)

/-- Exclude a split when its two smaller routes compose within the frozen box. -/
theorem no_smaller_recombination {maxCap : Nat} {f l r : Formula}
    (m : MinimalOutside maxCap f) (left : Smaller l f) (right : Smaller r f)
    (fixedL : ChoiceLearning.Fixed 1 l) (fixedR : ChoiceLearning.Fixed 1 r)
    (glue : Reached maxCap l → Reached maxCap r → Inside maxCap f) : False :=
  m.1.2 (glue (smaller_fixed_reached m left fixedL) (smaller_fixed_reached m right fixedR))

theorem normalized_binary_live {maxCap : Nat} {f : Formula} (escaped : Outside maxCap f) :
    (BinaryAffine.binaryCore (ChoiceLearning.prepareThree 1 f)).Satisfiable := by
  by_contra no
  have guard := (DirectRecognition.base_blocked_iff (ChoiceLearning.prepareThree 1 f)).mpr no
  have hit : CoveragePortfolio.run 0 f = some false := by
    simp [CoveragePortfolio.run, BicliqueAuto.combined, DirectRecognition.solve, guard]
  exact escaped.2 (Or.inr (Or.inr (Or.inl ⟨0, Nat.zero_le maxCap, false, hit⟩)))

theorem contains_ternary {maxCap : Nat} {f : Formula} (escaped : Outside maxCap f) :
    ∃ r ∈ f, r.length = 3 := by
  by_contra no
  have width : ∀ r ∈ f, r.length ≤ 2 := by
    intro row present
    have upper := escaped.1.1.1 row present
    have diff : row.length ≠ 3 := fun length => no ⟨row, present, length⟩
    omega
  let g := ChoiceLearning.saturate 1 f
  have empty : ChoicePath.remaining g = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro row present
    have used := List.mem_filter.mp present
    have short := ChoiceLearning.saturate_width 1 (by decide : 2 ≤ 2) width row used.1
    exact (Nat.not_lt_of_ge short) (of_decide_eq_true used.2)
  let t := (ChoiceLearning.context g).1
  have contextRows : (ChoiceLearning.context g).2 = [] := empty
  have stopped := escaped.1.2
  change (PinnedMatching.probeWith ChoiceRelaxation.preferred g []).map (! ·) = none at stopped
  have noAnswer :
      (PinnedMatching.runWith ChoiceRelaxation.preferred t [] []).map (! ·) = none := by
    change (PinnedMatching.runWith ChoiceRelaxation.preferred t []
      (ChoiceLearning.context g).2).map (! ·) = none at stopped
    rw [contextRows] at stopped
    exact stopped
  cases blocked : BinaryAffine.blocked t [] with
  | true => simp [PinnedMatching.runWith, blocked] at noAnswer
  | false =>
    cases matchResult : ChoiceRelaxation.preferred t [] <;>
      simp [PinnedMatching.runWith, blocked, matchResult, PinnedChoices.trim,
        ChoiceHelly.run, ChoiceHelly.sweep, ChoicePair.start, ChoiceLeaf.trim,
        ChoicePair.decideResidual, ChoicePair.emptyDomain] at noAnswer

theorem known_outside_size :
    BoxV2Irregular.formula.numVars = 21 ∧ BoxV2Irregular.formula.length = 40 := by
  decide +kernel

theorem audit_minimal_size {f : Formula} (m : MinimalOutside auditCap f) :
    f.numVars ≤ 21 ∧ (f.numVars = 21 → f.length ≤ 40) := by
  have no : ¬ Smaller BoxV2Irregular.formula f :=
    fun less => m.2 _ less BoxV2Irregular.outside
  refine ⟨?_, ?_⟩
  · by_contra tooMany
    apply no
    apply Prod.Lex.left
    rw [known_outside_size.1]
    omega
  · intro same
    by_contra tooLong
    apply no
    unfold Smaller rank
    rw [known_outside_size.1, same]
    apply Prod.Lex.right
    rw [known_outside_size.2]
    omega

theorem relay_contrast_not_minimal :
    ¬ MinimalOutside auditCap BoxV2RelayContrast.candidate := by
  intro m
  have count : BoxV2RelayContrast.candidate.numVars = 57 := by decide +kernel
  have bound := (audit_minimal_size m).1
  omega

end CanonicalResidual.Coverage.CoverageBoxV2
