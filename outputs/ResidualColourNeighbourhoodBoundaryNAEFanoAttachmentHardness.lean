import ResidualColourNeighbourhoodBoundaryNAEFanoAttachmentFixed

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FanoAttachments

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

set_option maxRecDepth 19700
set_option maxHeartbeats 4400000

private abbrev C := encCNF
private abbrev B := encBool

def Stable (f : Formula) : Prop :=
  JointFixed.IsJointFixed f ∧ LinearRows f ∧ core f = f ∧ ParityClosure.advance f = none

theorem padded_stable {f : Formula} (width : f.IsExactThreeDistinct) (linear : LinearRows f) :
    Stable (JointFixed.padded f) :=
  ⟨JointFixed.padded_joint_fixed width,padded_linear linear,padded_occurrence_core width,
    padded_linear_terminal width linear⟩

def stableFlag (f : Formula) : Bool :=
  JointFixed.fixedFlags f && (linearCheck f && ((core f == f) && (ParityClosure.advance f).isNone))

theorem stable_flag_exact (f : Formula) : stableFlag f = true ↔ Stable f := by
  cases seen : ParityClosure.advance f <;>
    simp [stableFlag,Stable,seen,JointFixed.fixed_flags_exact,linear_check_exact]

private theorem terminal_test_poly : ComputableInPolyTime (fun f => (ParityClosure.advance f).isNone) C B :=
  (beq ParityClosure.advance_poly (const none)).of_enc_eq
    (fun f => by cases ParityClosure.advance f <;> rfl)

theorem stable_flag_poly : ComputableInPolyTime stableFlag C B :=
  bool_and' JointFixed.fixed_flags_poly
    (bool_and' linear_check_poly (bool_and' (beq core_poly id') terminal_test_poly))

def StableLanguage : Set Formula := {f | Stable f ∧ f.NAESatisfiable}

def source (f : Formula) : Formula := Quotient.Closure.terminalImage f

theorem source_exact (f : Formula) : (source f).NAESatisfiable ↔ f ∈ PositiveOneInExactThreeSAT :=
  CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness.source_exact _ _

def hardImage (f : Formula) : Formula := JointFixed.padded (source f)

theorem image_poly : ComputableInPolyTime hardImage C C :=
  JointFixed.padded_poly.comp Quotient.Closure.terminal_image_poly

theorem image_stable (f : Formula) : Stable (hardImage f) :=
  padded_stable (CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness.source_shape _ _)
    (linear_from_source (Quotient.Closure.terminal_image_linear f))

theorem image_positive (f : Formula) : OneSAT.positiveCheck (hardImage f) = true :=
  padded_positive (Quotient.Closure.terminal_image_positive f)

theorem image_exact (f : Formula) : (hardImage f).NAESatisfiable ↔ f ∈ PositiveOneInExactThreeSAT :=
  (JointFixed.padded_sat (source f)).trans (source_exact f)

theorem image_strip (f : Formula) : JointFixed.checkedStrip (hardImage f) = some (source f) :=
  JointFixed.checked_strip_padded (source f)

theorem stable_npComplete : NPComplete C StableLanguage := by
  constructor
  · apply mem_NP_of_guard stable_flag_poly NAESAT.mem_NP
    intro f
    change (Stable f ∧ f.NAESatisfiable) ↔ (stableFlag f = true ∧ f.NAESatisfiable)
    rw [stable_flag_exact]
  · apply PositiveOneInExactThreeSAT_npComplete.2.trans
    refine ⟨hardImage,image_poly,fun f => ?_⟩
    change f ∈ PositiveOneInExactThreeSAT ↔ Stable (hardImage f) ∧ (hardImage f).NAESatisfiable
    rw [and_iff_right (image_stable f),image_exact]

theorem P_eq_NP_if_stable_decider (fallback : Formula → Bool)
    (time : ComputableInPolyTime fallback C B)
    (correct : ∀ f, Stable f → (fallback f = true ↔ f.NAESatisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have solve : PositiveOneInExactThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fallback ∘ hardImage,time.comp image_poly,fun f => ?_⟩
    exact ((correct _ (image_stable f)).trans (image_exact f)).symm
  exact PositiveOneInExactThreeSAT_npComplete.P_eq_NP_of_mem_P solve enc

def residualImage (f : Formula) : Formula := ParityClosure.close (source f)

theorem residual_image_poly : ComputableInPolyTime residualImage C C :=
  ParityClosure.close_poly.comp Quotient.Closure.terminal_image_poly

theorem residual_image_terminal (f : Formula) : ParityClosure.advance (residualImage f) = none :=
  (ParityClosure.terminal_iff _).mpr (ParityClosure.close_terminal (source f))

theorem residual_image_exact (f : Formula) : (residualImage f).NAESatisfiable ↔ f ∈ PositiveOneInExactThreeSAT :=
  (ParityClosure.close_sat (source f)).trans (source_exact f)

def ResidualLanguage : Set Formula := {f | ParityClosure.advance f = none ∧ f.NAESatisfiable}

theorem residual_npComplete : NPComplete C ResidualLanguage := by
  constructor
  · apply mem_NP_of_guard terminal_test_poly NAESAT.mem_NP
    intro f
    change (ParityClosure.advance f = none ∧ f.NAESatisfiable) ↔
      ((ParityClosure.advance f).isNone = true ∧ f.NAESatisfiable)
    cases ParityClosure.advance f <;> simp
  · apply PositiveOneInExactThreeSAT_npComplete.2.trans
    refine ⟨residualImage,residual_image_poly,fun f => ?_⟩
    change f ∈ PositiveOneInExactThreeSAT ↔
      ParityClosure.advance (residualImage f) = none ∧ (residualImage f).NAESatisfiable
    rw [and_iff_right (residual_image_terminal f),residual_image_exact]

#print axioms padded_stable
#print axioms stable_flag_poly
#print axioms image_stable
#print axioms image_positive
#print axioms image_exact
#print axioms image_strip
#print axioms stable_npComplete
#print axioms P_eq_NP_if_stable_decider
#print axioms residual_image_poly
#print axioms residual_image_terminal
#print axioms residual_image_exact
#print axioms residual_npComplete

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FanoAttachments
