import ResidualEmptyAffineBinaryFeedback
import ResidualSharedAffineBinaryProbeNative
import ResidualPrivateLinkCoreHardness

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.EmptyAffine

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 850000
set_option maxRecDepth 23000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := encPair C C
private abbrev Trial := encPair P R
private abbrev Stage := encPair P C

attribute [local irreducible] GuardImplicationTable.build retained in
theorem refresh_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => refresh p.1 p.2) P C := by
  let args := (GuardImplicationTable.build_poly.comp (snd C C)).prod (fst C C)
  exact listAppend' (snd C C) (retained_poly.comp args)

attribute [local irreducible] prepared refresh TwoSAT.solve in
theorem deepTest_poly :
    ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => deepTest p.1.1 p.1.2 p.2)
      Trial B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp
    (refresh_poly.comp ((fst P R).fst'.prod prepared_poly)))

attribute [local irreducible] deepTest in
theorem step_poly : ComputableInPolyTime (fun p : Work × CNF Nat => step p.1 p.2) Stage C := by
  let env := fst Stage R
  let row := snd Stage R
  let args := (env.fst'.fst'.prod env.snd').prod row
  let test := bool_or' (contains env.snd' row) (deepTest_poly.comp args)
  exact filterWithInput (test := fun (p : Work × CNF Nat) (r : Clause Nat) =>
    p.2.contains r || deepTest p.1.1 p.2 r) (fst P C).snd' test

attribute [local irreducible] work pool step in
theorem close_poly : ComputableInPolyTime close C C :=
  iterateWith (par := work) (step := step) work_poly ((length_list R).comp pool_poly)
    (const ([] : CNF Nat)) step_poly pool_poly.polyBounded_length
    (fun f i _ => length_encList_sublist R (rounds_sublist f i))

attribute [local irreducible] close TwoSAT.solve SharedBinaryProbeClosure.run in
theorem emptySourceRun_poly : ComputableInPolyTime emptySourceRun C O :=
  ite' (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp close_poly))
    (const (some false)) SharedBinaryProbeClosure.run_poly

attribute [local irreducible] AffineCertificate.extract emptySourceRun AffineFeedback.run in
theorem run_poly : ComputableInPolyTime run C O := by
  have extract : ComputableInPolyTime AffineCertificate.extract C (encList (encAffineEquation encNat)) :=
    AffineCertificate.extract_poly
  exact ite' ((listIsEmpty (encA := encAffineEquation encNat)).comp extract)
    emptySourceRun_poly AffineFeedback.run_poly

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.EmptyAffine

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.SharedBinaryProbeClosure

attribute [local irreducible] sourceImage Saturation.run AffineFeedback.run EmptyAffine.emptySourceRun

theorem hard_image_eq_binary_feedback (f : CNF Nat) :
    Saturation.run (sourceImage f) = EmptyAffine.emptySourceRun (sourceImage f) :=
  (hard_image_reaches_affine f).trans
    (EmptyAffine.emptySourceRun_eq (EmptyAffine.extract_empty_of_linear (source_ready f).linear)).symm

attribute [local irreducible] ComputableInPolyTime in
theorem source_binary_feedback_poly :
    ComputableInPolyTime (fun f => EmptyAffine.emptySourceRun (sourceImage f)) encCNF (encOption encBool) :=
  EmptyAffine.emptySourceRun_poly.comp source_poly

theorem P_eq_NP_of_binary_feedback_image_coverage
    (covered : ∀ f : CNF Nat, ∃ b, EmptyAffine.emptySourceRun (sourceImage f) = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_of_affine_image_coverage _ enc
  intro f
  obtain ⟨b,answer⟩ := covered f
  exact ⟨b,(EmptyAffine.emptySourceRun_eq
    (EmptyAffine.extract_empty_of_linear (source_ready f).linear)).symm.trans answer⟩

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core
