import ResidualColourDegreeAttachmentGirth
import ResidualColourDegreeAttachmentNative
import ResidualColourLargeGirthPaddingNative
import ResidualColourTwoPortDiscoveryNative

namespace CanonicalResidual.ColourApexFold.DegreeAttachment

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev InputGraph := LargeGirthPadding.InputGraph
abbrev encTarget := LargeGirthPadding.encTarget

private abbrev H := encTarget
private abbrev S := encOption H

set_option maxHeartbeats 560000

def base (g : InputGraph) : Graph := LargeGirthPadding.pad (SquareParityPadding.fromStandard g)

theorem base_scoped (g : InputGraph) : SquareParityPadding.Scoped (base g) :=
  LargeGirthPadding.pad_scoped (SquareParityPadding.fromStandard_scoped g)

theorem base_short_cycle_free (g : InputGraph) : ShortCycleFree (base g) := by
  have scopedSource := SquareParityPadding.fromStandard_scoped g
  have looplessSource := SquareParityPadding.fromStandard_loopless g
  exact ⟨LargeGirthPadding.raw_loopless scopedSource looplessSource,
    LargeGirthPadding.raw_no_triangle scopedSource looplessSource,
    LargeGirthPadding.raw_no_square scopedSource looplessSource⟩

theorem base_exact (g : InputGraph) : Colourable (base g) 3 ↔ g ∈ ThreeColoring :=
  (LargeGirthPadding.pad_exact (SquareParityPadding.fromStandard_scoped g)).trans
    (SquareParityPadding.fromStandard_exact g)

def embed (cap : Nat) (g : InputGraph) : Graph := PairQuotient.normalize (attach (cap+2) (base g))

theorem embed_poly (cap : Nat) : ComputableInPolyTime (embed cap) encGraph H :=
  PairQuotient.normalize_poly.comp ((attach_poly (cap+2)).comp
    (LargeGirthPadding.pad_poly.comp SquareParityPadding.fromStandard_poly))

theorem embed_exact (cap : Nat) (g : InputGraph) : Colourable (embed cap g) 3 ↔ g ∈ ThreeColoring :=
  (PairQuotient.normalize_exact _ 3).trans ((attach_exact (base_scoped g)).trans (base_exact g))

theorem run_eq_of_normal_and_step {cap : Nat} {g : Graph} (normal : PairQuotient.normalize g = g)
    (unchanged : TwoPortProjection.Discovery.step cap g = some g) :
    TwoPortProjection.Discovery.run cap g = some g := by
  unfold TwoPortProjection.Discovery.run
  rw [normal]
  exact Function.iterate_fixed (show TwoPortProjection.Discovery.advance cap (some g) = some g from unchanged) _

private theorem is_normalized (g : Graph) : PairQuotient.normalize (PairQuotient.normalize g) =
    PairQuotient.normalize g := by
  change (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent (PairQuotient.normalize g) e.1 e.2)) =
    (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent g e.1 e.2))
  apply congrArg (fun es => (g.1,es))
  apply List.filter_congr
  intro e listed
  have v := PairQuotient.mem_pool.mp listed
  exact PairQuotient.normalize_adjacent v.1 v.2.1

theorem embed_joint_fixed (cap : Nat) (g : InputGraph) :
    OrientationFeedback.run (embed cap g) = some (embed cap g) ∧
      TwoPortProjection.Discovery.run cap (embed cap g) = some (embed cap g) := by
  obtain ⟨first,next⟩ := normalized_joint_fixed cap (base_scoped g) (base_short_cycle_free g)
  exact ⟨first,run_eq_of_normal_and_step (is_normalized _) next⟩

def JointFixedColourable (cap : Nat) : Set Graph := {g |
  (OrientationFeedback.run g = some g ∧ TwoPortProjection.Discovery.run cap g = some g) ∧ Colourable g 3}

theorem reduction (cap : Nat) : PolyTimeReducible encGraph H ThreeColoring (JointFixedColourable cap) := by
  refine ⟨embed cap,embed_poly cap,fun g => ?_⟩
  exact ⟨fun good => ⟨embed_joint_fixed cap g,(embed_exact cap g).mpr good⟩,
    fun good => (embed_exact cap g).mp good.2⟩

theorem joint_fixed_npHard (cap : Nat) : NPHard H (JointFixedColourable cap) :=
  ThreeColoring_npHard.trans (reduction cap)

theorem threeSAT_to_joint_fixed (cap : Nat) : PolyTimeReducible encCNF H ThreeSAT (JointFixedColourable cap) :=
  polyTimeReducible_ThreeSAT_ThreeColoring.trans (reduction cap)

private def knownNo : Graph := ([0],[(0,0)])

private theorem knownNo_uncolourable : ¬ Colourable knownNo 3 := by
  rintro ⟨paint,fit⟩
  exact fit 0 (by decide) 0 (by decide) (by decide) rfl

private def screen (cap : Nat) (g : Graph) : Graph :=
  if TwoPortProjection.Discovery.run cap g == some g then g else knownNo

attribute [local irreducible] TwoPortProjection.Discovery.run in
private theorem screen_poly (cap : Nat) : ComputableInPolyTime (screen cap) H H := by
  let self : ComputableInPolyTime (fun g : Graph => some g) H S := optionSome H
  have test := beq (TwoPortProjection.Discovery.run_poly cap) self
  exact test.ite (id' (encIn := H)) (const (encOut := H) knownNo)

theorem joint_fixed_to_orientation_fixed (cap : Nat) :
    PolyTimeReducible H H (JointFixedColourable cap) LargeGirthPadding.FixedColourable := by
  refine ⟨screen cap,screen_poly cap,fun g => ?_⟩
  change ((OrientationFeedback.run g = some g ∧ TwoPortProjection.Discovery.run cap g = some g) ∧ Colourable g 3) ↔
    (OrientationFeedback.run (screen cap g) = some (screen cap g) ∧ Colourable (screen cap g) 3)
  by_cases h : TwoPortProjection.Discovery.run cap g = some g
  · have result : screen cap g = g := ite_eq_left (beq_iff_eq.mpr h)
    simp only [result,h,and_true]
  · have no : (TwoPortProjection.Discovery.run cap g == some g) ≠ true := fun eq => h (beq_iff_eq.mp eq)
    have result : screen cap g = knownNo := ite_eq_right no
    simp only [result,h,and_false,false_and,knownNo_uncolourable]

theorem joint_fixed_to_threeColouring (cap : Nat) :
    PolyTimeReducible H encGraph (JointFixedColourable cap) ThreeColoring :=
  (joint_fixed_to_orientation_fixed cap).trans LargeGirthPadding.fixed_to_threeColouring

theorem joint_fixed_npComplete (cap : Nat) : NPComplete H (JointFixedColourable cap) :=
  ⟨(joint_fixed_to_threeColouring cap).mem_NP ThreeColoring_npComplete.1,joint_fixed_npHard cap⟩

theorem P_eq_NP_of_joint_fixed_solver (cap : Nat) (solve : Graph → Bool)
    (fast : ComputableInPolyTime solve H encBool)
    (correct : ∀ g,OrientationFeedback.run g = some g →
      TwoPortProjection.Discovery.run cap g = some g → (solve g = true ↔ Colourable g 3))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨solve ∘ embed cap,fast.comp (embed_poly cap),fun g =>
    ((correct (embed cap g) (embed_joint_fixed cap g).1 (embed_joint_fixed cap g).2).trans
      (embed_exact cap g)).symm⟩

end CanonicalResidual.ColourApexFold.DegreeAttachment
