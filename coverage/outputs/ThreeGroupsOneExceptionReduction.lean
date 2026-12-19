import ThreeGroupsOneException

/-! Reduction of the classification hypotheses using the existing soundness theorems. -/
namespace CanonicalResidual.Coverage.ThreeGroupsOneException

open Cslib.Logic.PL SemanticSupport ProjectionWidth

theorem original_hypothesis_refuted : ¬ OriginalCoverageHypothesis := by
  intro coverage
  exact four_row_original_escape.2 (coverage _ four_row_original_escape.1)

theorem covered_iff_single_on_sat {v : View} (sat : v.source.Satisfiable) :
    Covered v ↔ WholeTableSingle v.source := by
  constructor
  · rintro ⟨c,hit⟩
    cases c with
    | localCompatibility => exact (local_sound hit sat).elim
    | anchorCapacity => exact (anchor_sound hit sat).elim
    | affine => exact (affine_sound hit sat).elim
    | oneException => exact hit
  · exact fun one => ⟨.oneException,one⟩

theorem rewrite_iff_single_on_sat {ver : Version} {f : Formula} (sat : f.Satisfiable) :
    RewriteCovered ver f ↔ ∃ v, ver.rewrite f v ∧ WholeTableSingle v.source := by
  constructor
  · rintro ⟨v,rule,covered⟩
    have target := (faithful_sat (ver.rewriteFaithful f v rule)).mpr sat
    exact ⟨v,rule,(covered_iff_single_on_sat target).mp covered⟩
  · rintro ⟨v,rule,single⟩
    exact ⟨v,rule,.oneException,single⟩

end CanonicalResidual.Coverage.ThreeGroupsOneException

#print axioms CanonicalResidual.Coverage.ThreeGroupsOneException.original_hypothesis_refuted
#print axioms CanonicalResidual.Coverage.ThreeGroupsOneException.rewrite_iff_single_on_sat
