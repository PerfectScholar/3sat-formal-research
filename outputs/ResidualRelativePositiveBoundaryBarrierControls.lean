import ResidualRelativePositiveBoundaryReadyBarrierNative

namespace CanonicalResidual.RelativePositiveBoundary.Barrier.Controls

open Cslib.Logic.PL Cslib.Complexity
open ReadyImage (ValidOffer OffersSummary reduce reduce_has_valid_offer reduce_has_summary report names)
open WideRelativeCompletion.ReportElimination (extract outside)

def consistent : CNF Nat := [[(0,true)],[(0,true)]]
def inconsistent : CNF Nat := [[(0,true)],[(0,false)]]

theorem consistent_sat : consistent ∈ ThreeSAT := by
  refine ⟨?_,fun _ => true,rfl⟩
  intro c used
  have same : c = [(0,true)] := by simpa [consistent] using used
  subst c
  decide

theorem inconsistent_unsat : inconsistent ∉ ThreeSAT := by
  rintro ⟨_,a,yes⟩
  cases h : a 0 <;> simp [inconsistent,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at yes

theorem same_exterior : (source consistent).1 = (source inconsistent).1 := by rfl

theorem same_report_dimensions :
    (report (source consistent).2).1 = (report (source inconsistent).2).1 ∧
    (report (source consistent).2).2.1 = (report (source inconsistent).2).2.1 ∧
    (report (source consistent).2).2.2 = (report (source inconsistent).2).2.2 := by
  exact ⟨rfl,rfl,rfl⟩

theorem matched_offers :
    ValidOffer (reduce consistent) ∧ ValidOffer (reduce inconsistent) ∧
      ¬ OffersSummary (reduce consistent) ∧ OffersSummary (reduce inconsistent) :=
  ⟨reduce_has_valid_offer consistent,reduce_has_valid_offer inconsistent,
    fun has => (reduce_has_summary consistent).mp has consistent_sat,
    (reduce_has_summary inconsistent).mpr inconsistent_unsat⟩

theorem both_omit_least :
    normalize (source consistent).1 (source consistent).2 = none ∧
      normalize (source inconsistent).1 (source inconsistent).2 = none :=
  ⟨normalization_declines (v := 0) (f := prepare consistent) (by decide),
    normalization_declines (v := 0) (f := prepare inconsistent) (by decide)⟩

/-- info: (7, 6, 7, 6, true, true) -/
#guard_msgs in
#eval
  let left := reduce consistent
  let right := reduce inconsistent
  let p := report (source consistent).2
  let r := report (source inconsistent).2
  (p.2.1.length,p.2.2.length,r.2.1.length,r.2.2.length,
    (extract p.1 left.1).isSome,(extract r.1 right.1).isSome)

end CanonicalResidual.RelativePositiveBoundary.Barrier.Controls
