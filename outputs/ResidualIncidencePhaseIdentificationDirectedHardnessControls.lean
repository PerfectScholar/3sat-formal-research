import ResidualIncidencePhaseIdentificationDirectedHardnessNative
import ResidualIncidencePhaseIdentificationDirectedHardnessScope

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Hardness.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 1950000

abbrev noSource : Rows := PairEraseSemantic.emptyCube

def yesSource : Rows := noSource.dropLast ++ [[(0,true),(1,true),(2,false)]]

theorem same_supports :
    yesSource.map (List.map Prod.fst) = noSource.map (List.map Prod.fst) := by
  exact beq_iff_eq.mp (by decide +kernel)

theorem opposite_source_answers : yesSource ∈ EUThreeSAT ∧ noSource ∉ EUThreeSAT := by
  refine ⟨⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),fun _ => false,by decide +kernel⟩,?_⟩
  exact fun h => PairEraseSemantic.emptyCube_unsat h.2

theorem both_targets_start_satisfiable :
    (reduce noSource).eval (fun v => v == 3) = true ∧ (reduce yesSource).eval (fun v => v == 3) = true :=
  ⟨(reduce_promise noSource).2.1,(reduce_promise yesSource).2.1⟩

theorem opposite_pair_answers (symmetric : Bool) :
    Requested symmetric (reduce noSource) ∧ ¬ Requested symmetric (reduce yesSource) :=
  ⟨(reduce_requested symmetric noSource).mpr opposite_source_answers.2,
    fun yes => (reduce_requested symmetric yesSource).mp yes opposite_source_answers.1⟩

private theorem no_offer {f : Rows} {x y : Nat}
    (same : certifies f (x,y,false) = false) (opposite : certifies f (x,y,true) = false) :
    anyCandidate f x y = none := by
  have lo : allows (Contextual.context f x y).1 (Contextual.context f x y).2 false = false := same
  have hi : allows (Contextual.context f x y).1 (Contextual.context f x y).2 true = false := opposite
  simp [anyCandidate,lo,hi]

theorem scanned_graph_misses_pair (f : Rows) :
    ¬ Reachability.Arc (Reachability.discover (wrap f)).2 0 1 ∧
      ¬ Reachability.Arc (Reachability.discover (wrap f)).2 1 0 := by
  constructor
  · rintro ⟨e,used,l,r⟩
    have issue : anyCandidate (wrap f) 0 1 = some e :=
      by simpa only [l,r] using Reachability.discover_exact.mp used
    have none : anyCandidate (wrap f) 0 1 = Option.none :=
      no_offer (existing_checks_refuse f false false).1 (existing_checks_refuse f false true).1
    rw [none] at issue
    cases issue
  · rintro ⟨e,used,l,r⟩
    have issue : anyCandidate (wrap f) 1 0 = some e :=
      by simpa only [l,r] using Reachability.discover_exact.mp used
    have none : anyCandidate (wrap f) 1 0 = Option.none :=
      no_offer (existing_checks_refuse f true false).1 (existing_checks_refuse f true true).1
    rw [none] at issue
    cases issue

#print axioms same_supports
#print axioms opposite_source_answers
#print axioms both_targets_start_satisfiable
#print axioms opposite_pair_answers
#print axioms scanned_graph_misses_pair

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Hardness.Controls
