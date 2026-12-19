import ResidualUniformAutarkyTwist
import ResidualPureSweepBarrier

/-! The joint fallback remains hard after both fixed-polarity searches. -/
namespace CanonicalResidual.UniformAutarky

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

private def parameter (f : CNF Nat) : Nat := (BinaryLookahead.reduce f).length+32

def image (f : CNF Nat) : CNF Nat :=
  PolarityChange.formula (mask (parameter f)) (PureSweep.connectedImage f)

theorem image_poly : ComputableInPolyTime image encCNF encCNF := by
  have len : ComputableInPolyTime (fun f : CNF Nat => f.length+32) encCNF encUnary := by fun_prop
  have count := (unary_to_binary.comp len).comp BinaryLookahead.reduce_poly
  have h := (PolarityChange.formula_poly (mask := mask) mask_poly).comp
    (count.prod PureSweep.connectedImage_poly)
  exact h.of_enc_eq fun _ => rfl

theorem image_sat (f : CNF Nat) : (image f).Satisfiable ↔ f ∈ ThreeSAT :=
  (PolarityChange.formula_sat ..).trans (PureSweep.connectedImage_sat f)

theorem image_mono (f : CNF Nat) : MonochromaticOccurrences (image f) :=
  padded_monochromatic (parameter f) (by unfold parameter; omega) (BinaryLookahead.reduce f)

theorem image_fixed (f : CNF Nat) : prepare (image f) = image f :=
  prepare_of_fixed (fixed_of_monochromatic (image_mono f) true)
    (fixed_of_monochromatic (image_mono f) false)

private theorem shape (f : CNF Nat) : DistinctSupports.DistinctThree (image f) :=
  PolarityChange.shape_formula (PureSweep.connectedImage_shape f) _

private theorem no_small (f : CNF Nat) :
    AutarkyWidth.NoSmallAutarky (image f) (image f).length.log2 := by
  intro assigned a sub nonempty safe
  have occurs : assigned ⊆ (PureSweep.connectedImage f).vars.toFinset := by
    simpa only [image,PolarityChange.vars_formula] using sub
  have lower := PureSweep.connectedImage_no_small_autarky f assigned _ occurs nonempty
    (PolarityChange.autarky_to_original safe)
  simpa only [image,PolarityChange.formula,List.length_map] using lower

private theorem connected (f : CNF Nat) :
    Components.blocks (encode (image f)) = {vars (encode (image f))} := by
  apply PureSweep.components_of_hub _ (shape f)
  · rw [image,PolarityChange.vars_formula]
    exact PureSweep.hub_occurs f
  · intro v live
    rw [image,PolarityChange.vars_formula] at live
    obtain ⟨r,hr,atV,atHub⟩ := ScopePadding.autarkyPad_hub (parameter f) (BinaryLookahead.reduce f) live
    refine ⟨PolarityChange.row (mask (parameter f)) r,List.mem_map_of_mem hr,?_⟩
    rw [PolarityChange.support_row]
    exact ⟨atV,atHub⟩

private theorem no_common (f : CNF Nat) : CommonPivot.tryCommon (image f) = none := by
  let src := PureSweep.connectedImage f
  have width : ∀ r ∈ src, r.length = 3 := fun r hr => ((PureSweep.connectedImage_shape f).1 r hr).1
  have test : BatchBinary.shape ([],src) = true :=
    (BatchBinary.shape_iff _).mpr ⟨by simp [LocalBinary.Binary],width⟩
  have no : CommonPivot.find src = none := by
    have inactive := PureSweep.no_shared_pivot f
    change CommonPivot.tryCommon src = none at inactive
    rw [CommonPivot.tryCommon,BinaryPairScan.start_ternary src width,CommonPivot.tryPivot] at inactive
    cases h : CommonPivot.find src
    · rfl
    · simp [test,h] at inactive
  have transformed : CommonPivot.find (image f) = none :=
    PolarityChange.find_formula_none _ src no
  unfold CommonPivot.tryCommon CommonPivot.tryPivot
  rw [BinaryPairScan.start_ternary (image f) (fun r hr => ((shape f).1 r hr).1)]
  simp [transformed]

private theorem phase_bad (f : CNF Nat) (v : Nat) (b : Bool)
    (live : (BinaryLookahead.pin (image f) v b).Satisfiable) :
    ¬BoundaryStates.MajorityClosed (fun x => (BinaryLookahead.pin (image f) v b).eval x = true) := by
  obtain ⟨a,ha⟩ := live
  have original := (PolarityChange.pin_eval (mask (parameter f)) (PureSweep.connectedImage f) v b a).mp ha
  intro closed
  exact PureSweep.padded_phase_nonclosed (parameter f) ⟨_,original⟩
    (PolarityChange.pin_closed_to_original closed)

def RemainingSAT : Set (CNF Nat) := {f |
  MonochromaticOccurrences f ∧ Components.blocks (encode f) = {vars (encode f)} ∧
    AutarkyWidth.NoSmallAutarky f f.length.log2 ∧ prepare f = f ∧
    CommonPivot.tryCommon f = none ∧ BinaryLookahead.tryLook f = none ∧ BinaryPairScan.tryGroups f = none ∧
    f ∈ ThreeSAT}

theorem remaining_npHard : NPHard encCNF RemainingSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨image,image_poly,fun f => ?_⟩
  let g := image f
  have width : ∀ r ∈ g, r.length ≤ 3 := fun r hr => ((shape f).1 r hr).1.le
  have ok : BinaryLookahead.widthTest g = true := List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  have size : 3 ≤ g.length := by
    simpa only [g,image,PolarityChange.formula,List.length_map] using PureSweep.connectedImage_large f
  constructor
  · intro yes
    have model : g.Satisfiable := (image_sat f).mpr yes
    have skip : BinaryLookahead.scan g = none :=
      BinaryLookahead.scan_of_nonclosed_phases model (phase_bad f)
    have no : BinaryLookahead.tryLook g = none := by simp [BinaryLookahead.tryLook,ok,skip]
    exact ⟨image_mono f,connected f,no_small f,image_fixed f,no_common f,no,
      BinaryPairScan.distinct_falls_through g (shape f) size,width,model⟩
  · rintro ⟨_,_,_,_,_,_,_,_,model⟩
    exact (image_sat f).mp model

theorem semantic_split_iff (f : CNF Nat) :
    BinaryLookahead.SemanticallySplits (image f) ↔ f ∉ ThreeSAT := by
  constructor
  · rintro ⟨v,_,closed⟩ yes
    obtain ⟨a,model⟩ := (image_sat f).mpr yes
    exact phase_bad f v (a v) ⟨a,(BinaryLookahead.pin_eval ..).mpr ⟨rfl,model⟩⟩ (closed _)
  · intro no
    have hub : 0 ∈ (image f).vars := by
      rw [image,PolarityChange.vars_formula]
      exact PureSweep.hub_occurs f
    refine ⟨0,hub,fun b a _ _ ha _ _ => ?_⟩
    exact (no ((image_sat f).mp ⟨a,((BinaryLookahead.pin_eval ..).mp ha).2⟩)).elim

theorem semantic_split_coNPHard : coNPHard encCNF {f |
    MonochromaticOccurrences f ∧ Components.blocks (encode f) = {vars (encode f)} ∧
    AutarkyWidth.NoSmallAutarky f f.length.log2 ∧ BinaryLookahead.SemanticallySplits f} := by
  apply ThreeSAT_npHard.compl.trans
  exact ⟨image,image_poly,fun f =>
    ⟨fun no => ⟨image_mono f,connected f,no_small f,(semantic_split_iff f).mpr no⟩,
      fun result => (semantic_split_iff f).mp result.2.2.2⟩⟩

end CanonicalResidual.UniformAutarky

#print axioms CanonicalResidual.UniformAutarky.image_fixed
#print axioms CanonicalResidual.UniformAutarky.remaining_npHard
#print axioms CanonicalResidual.UniformAutarky.semantic_split_coNPHard
