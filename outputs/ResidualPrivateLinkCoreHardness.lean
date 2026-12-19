import ResidualPrivateLinkCoreRouting

/-! The #726 hard image survives the actual normalized #1588 entry. -/
namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 1200000
set_option maxRecDepth 22500

private abbrev previous (f : CNF Nat) := TwoTerminal.SignedIncidence.Components.toCore f

abbrev Residual := {f : CNF Nat // Ready f}
def encResidual : Residual ↪ List Bool := (Function.Embedding.subtype _).trans encCNF
def residualSAT : Set Residual := {f | f.1.Satisfiable}

def sourceImage (f : CNF Nat) : CNF Nat := (previous f).val

theorem source_ready (f : CNF Nat) : Ready (sourceImage f) := by
  refine ⟨(previous f).property.1,(previous f).property.2.1,?_⟩
  intro v used b
  exact TwoTerminal.SignedIncidence.Components.retained_count (f := LinearEncoding.reduce f) used b

theorem source_correct (f : CNF Nat) : (sourceImage f).Satisfiable ↔ f ∈ EUThreeSAT :=
  TwoTerminal.SignedIncidence.Components.toCore_correct f

theorem source_poly : ComputableInPolyTime sourceImage encCNF encCNF :=
  TwoTerminal.SignedIncidence.Components.toCore_poly.of_enc_eq (fun _ => rfl)

theorem source_nonempty (f : CNF Nat) : sourceImage f ≠ [] := by
  let g := LinearEncoding.reduce f
  let tag : TwoTerminal.ThreeBoundaryPadding.Tag := (TwoTerminal.ThreeBoundaryPadding.spare 0,0)
  have spare : TwoTerminal.ThreeBoundaryPadding.spare 0 ∈ TwoTerminal.ThreeBoundaryPadding.connectors 0 g := by
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (by decide : 0 < 0+3)))
  have tagged : tag ∈ TwoTerminal.ThreeBoundaryPadding.tags 0 g := by
    exact List.mem_flatMap.mpr ⟨TwoTerminal.ThreeBoundaryPadding.spare 0,spare,by decide +kernel⟩
  let row := (TwoTerminal.ThreeBoundaryPadding.gadget tag).headD []
  have inside : row ∈ TwoTerminal.ThreeBoundaryPadding.gadget tag := by decide +kernel
  have kept : row ∈ sourceImage f :=
    List.mem_dedup.mpr (TwoTerminal.ThreeBoundaryPadding.own tagged inside)
  intro empty
  rw [empty] at kept
  exact List.not_mem_nil kept

def toResidual (f : CNF Nat) : Residual := ⟨Saturation.prepare (sourceImage f),prepare_ready (source_ready f)⟩

theorem toResidual_poly : ComputableInPolyTime toResidual encCNF encResidual :=
  (Saturation.prepare_poly.comp source_poly).of_enc_eq (fun _ => rfl)

theorem normalized_hard_image (f : CNF Nat) : (toResidual f).val = FourLiteralCollapse.normal (sourceImage f) :=
  prepare_is_normal (source_ready f)

theorem toResidual_correct (f : CNF Nat) : (toResidual f).val.Satisfiable ↔ f ∈ EUThreeSAT :=
  (Saturation.prepare_sat _).trans (source_correct f)

theorem residual_complete : NPComplete encResidual residualSAT := by
  have hard : NPHard encResidual residualSAT :=
    EUThreeSAT_npHard.trans ⟨toResidual,toResidual_poly,fun f => (toResidual_correct f).symm⟩
  have project : ComputableInPolyTime Subtype.val encResidual encCNF := by
    obtain ⟨_,_,code⟩ := (id' (encIn := encCNF)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encResidual encCNF residualSAT ThreeSAT :=
    ⟨Subtype.val,project,fun p => by
      change p.1.Satisfiable ↔ (∀ r ∈ p.1,r.length ≤ 3) ∧ p.1.Satisfiable
      exact (and_iff_right (fun r used => (p.2.linear.1 r used).1.le)).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,hard⟩

theorem P_eq_NP_of_residual_solver (ask : Residual → Bool) (native : ComputableInPolyTime ask encResidual encBool)
    (correct : ∀ f, ask f = true ↔ f.val.Satisfiable) {Input : Type} (enc : Input ↪ List Bool) :
    P enc = NP enc :=
  residual_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun f => (correct f).symm⟩) enc

theorem hard_image_reaches_affine (f : CNF Nat) :
    Saturation.run (sourceImage f) = PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.run (sourceImage f) :=
  run_reaches_affine (source_ready f) (source_nonempty f)

attribute [local irreducible] ComputableInPolyTime sourceImage
  PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.run in
theorem P_eq_NP_of_affine_image_coverage
    (covered : ∀ f : CNF Nat, ∃ b, PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.run
      (sourceImage f) = some b) {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let verdict (f : CNF Nat) :=
    (PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.run (sourceImage f)).getD false
  have query : ComputableInPolyTime (fun f : CNF Nat =>
      PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.run (sourceImage f))
      encCNF (encOption encBool) :=
    PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.run_poly.comp source_poly
  have time : ComputableInPolyTime verdict encCNF encBool :=
    optionGetDWithInput query (const false)
  have inP : EUThreeSAT ∈ P encCNF := by
    refine mem_P.mpr ⟨verdict,time,fun f => ?_⟩
    obtain ⟨b,answer⟩ := covered f
    have exactAnswer := Saturation.run_exact ((hard_image_reaches_affine f).trans answer)
    have correct : verdict f = true ↔ (sourceImage f).Satisfiable := by
      simpa only [verdict,answer,Option.getD_some] using exactAnswer
    exact (correct.trans (source_correct f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core
