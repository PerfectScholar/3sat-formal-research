import ThreeGroupsOneExceptionReduction
import ThreeGroupsOneExceptionRestrictedReplay

/-! Attempt of the single-step registered rewrite hypothesis, using the
existing four-row case and exact restricted replays of the old matcher. -/
namespace CanonicalResidual.Coverage.ThreeGroupsOneException

open Cslib.Logic.PL SemanticSupport ProjectionWidth

set_option maxRecDepth 5000

private def specific : Formula := FourColumnDisjointExceptions.formula

private theorem specific_sat : specific.Satisfiable :=
  ⟨fun v => (585 : Nat).testBit v,by decide +kernel⟩

private theorem full_excludes : ((BicliqueAuto.make specific).map hornAudit).all id = true := by
  decide +native

private theorem selective_excludes :
    ((BicliqueAuto.Selective.make specific).map hornAudit).all id = true := by
  decide +native

private theorem fanout_excludes : hornAudit (fanoutCNF specific) = true := by
  have graph : directGraph specific = FourColumnDisjointExceptions.rawGraph :=
    FourColumnDisjointExceptions.literal_graph
  unfold fanoutCNF
  rw [graph]
  decide +native

theorem four_row_no_known_rewrite_hits (audited : Formula → Prop) :
    ¬ RewriteCovered (current audited) specific := by
  intro covered
  obtain ⟨v,rule,single⟩ := (rewrite_iff_single_on_sat specific_sat).mp covered
  change KnownRewrite specific v at rule
  cases rule with
  | biclique hit =>
    have no := full_excludes
    rw [hit] at no
    simp only [labeledView] at single
    exact hornAudit_excludes (by simpa using no) single
  | selective hit =>
    have no := selective_excludes
    rw [hit] at no
    simp only [labeledView] at single
    exact hornAudit_excludes (by simpa using no) single
  | fanout _ _ => exact hornAudit_excludes fanout_excludes single

theorem registered_rewrite_hypothesis_refuted (audited : Formula → Prop) :
    ¬ RewriteCoverageHypothesis (current audited) := by
  intro h
  rcases h specific four_row_original_escape.1 with direct | rewrite
  · exact four_row_original_escape.2 direct
  · exact four_row_no_known_rewrite_hits audited rewrite

theorem four_row_core_only (audited : Formula → Prop) :
    CoreOnlyEscape (current audited) FourColumnDisjointExceptions.formula :=
  ⟨four_row_original_escape,⟨true,four_row_core_hit⟩,four_row_no_known_rewrite_hits audited⟩

end CanonicalResidual.Coverage.ThreeGroupsOneException

#print axioms CanonicalResidual.Coverage.ThreeGroupsOneException.original_hypothesis_refuted
#print axioms CanonicalResidual.Coverage.ThreeGroupsOneException.registered_rewrite_hypothesis_refuted

