import BoxV2IrregularDomain
import BoxV2IrregularFanout

/-! One outside witness for the frozen CoverageBoxV2. No new decision rule
or compiler is used. The SAT model only transfers rejection soundness. -/
namespace CanonicalResidual.Coverage.BoxV2Irregular

open Cslib.Logic.PL ProjectionWidth SemanticSupport
open ThreeGroupsOneException

theorem controls_inside : CoverageBoxV2.Inside CoverageBoxV2.auditCap K33.formula ∧
    CoverageBoxV2.Inside CoverageBoxV2.auditCap FourColumnDisjointExceptions.formula :=
  ⟨CoverageBoxV2.k33_inside,CoverageBoxV2.four_row_inside _⟩

private theorem original_guard : DirectRecognition.blockedBase formula = false := by
  cases h : DirectRecognition.blockedBase formula
  · rfl
  · exact ((DirectRecognition.base_blocked_iff formula).mp h binary_live).elim

theorem original_hall_declines (cap : Nat) : DirectRecognition.solve cap formula = none := by
  simp [DirectRecognition.solve,original_guard,actual_direct_input]

theorem portfolio_declines {cap : Nat} (small : cap ≤ CoverageBoxV2.auditCap) :
    CoveragePortfolio.run cap formula = none := by
  change cap ≤ 15 at small
  have fan := fanout_no_below_nineteen cap (by omega)
  simp [CoveragePortfolio.run,BicliqueAuto.combined,normalized_id,original_hall_declines,
    BicliqueAuto.solve,full_biclique_declines,BicliqueAuto.Selective.solve,selective_biclique_declines,fan]

private theorem no_v2_column {v : View} (sat : v.source.Satisfiable)
    (notSingle : ¬ WholeTableSingle v.source)
    (notZero : DirectRecognition.solve 0 v.source ≠ some true) : ¬ V2.Covered v := by
  rintro ⟨c,h⟩
  cases c with
  | localCompatibility => exact local_sound h sat
  | anchorCapacity => exact anchor_sound h sat
  | affine => exact affine_sound h sat
  | matching => exact h.elim notSingle notZero

theorem original_not_covered : ¬ V2.Covered (original formula) := by
  apply no_v2_column model
  · rintro ⟨e,single,_⟩
    exact actual_exception_count_ne_one (congrArg List.length single)
  · change DirectRecognition.solve 0 formula ≠ some true
    rw [original_hall_declines]
    simp

private theorem none_some_absurd {α : Type} {a : α} (h : (none : Option α) = some a) : False := by
  cases h

theorem rewrites_not_covered : ¬ ∃ v, KnownRewrite formula v ∧ V2.Covered v := by
  rintro ⟨v,rule,hit⟩
  have sat := (faithful_sat (known_rewrite_faithful rule)).mpr model
  cases rule with
  | biclique yes => exact none_some_absurd (full_biclique_declines.symm.trans yes)
  | selective yes => exact none_some_absurd (selective_biclique_declines.symm.trans yes)
  | fanout _ _ =>
    have out : fanoutCNF formula = FanoutReplay.out := by
      unfold fanoutCNF FanoutReplay.out FanoutReplay.graph
      rw [literal_graph]
    apply (no_v2_column sat ?_ ?_) hit
    · change ¬ WholeTableSingle (fanoutCNF formula)
      rw [out]
      exact FanoutReplay.not_single
    · change DirectRecognition.solve 0 (fanoutCNF formula) ≠ some true
      rw [out,FanoutReplay.zero_declines]
      simp

theorem core_declines : ¬ CoverageBoxV2.CoreAnswered CoverageBoxV2.auditCap formula := by
  rintro (⟨cap,small,b,hit⟩ | hit | hit)
  · exact none_some_absurd ((portfolio_declines small).symm.trans hit)
  · exact AffinePairSaturation.rejectBeforeCover_sound hit ⟨fixed_366.1,model⟩
  · exact AffinePairSaturation.BinaryReplay.rejectAfterTwo_sound hit model

theorem outside : CoverageBoxV2.Outside CoverageBoxV2.auditCap formula := by
  refine ⟨⟨fixed_366,actual_368⟩,?_⟩
  rintro (direct | rewritten | core)
  · exact original_not_covered direct
  · exact rewrites_not_covered rewritten
  · exact core_declines core

end CanonicalResidual.Coverage.BoxV2Irregular

namespace CanonicalResidual.Coverage.CoverageBoxV2

theorem exists_outside : ∃ f, CoverageBoxV2.Outside CoverageBoxV2.auditCap f :=
  ⟨BoxV2Irregular.formula,BoxV2Irregular.outside⟩

end CanonicalResidual.Coverage.CoverageBoxV2

#print axioms CanonicalResidual.Coverage.CoverageBoxV2.exists_outside
