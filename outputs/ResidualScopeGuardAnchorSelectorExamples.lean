import ResidualScopeGuardAnchorSelector
import ResidualScopeGuardAnchorPolarityExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector.Examples

open Cslib.Logic.PL

def ns : List Nat := [0,1,2]

def odd : CNF Nat := GuardAnchorPolarity.Examples.odd

def base : CNF Nat := bans (prepare (odd,ns))

theorem only_triples_in_odd : base.map List.length = [3,3,3,3,3,3] := by decide +kernel

theorem reused_obligations_decide_differently :
    (query base [[0],[1]]).Satisfiable ∧ ¬ (query base [[0],[1],[2]]).Satisfiable := by
  constructor
  · exact ⟨fun v => v != 2,by decide +kernel⟩
  · rintro ⟨a,yes⟩
    have width : ∀ r ∈ odd, r.length ≤ 2 := by decide
    obtain ⟨oriented,cover⟩ := (query_exact (p := (odd,ns)) width [[0],[1],[2]] a).mp yes
    have select (v : Nat) (hv : v ∈ ns) : a v = true := by
      have obligation : [v] ∈ ([[0],[1],[2]] : List (List Nat)) := List.mem_map_of_mem (f := fun w => [w]) hv
      simpa using cover [v] obligation
    have every : selected ns a = ns := List.filter_eq_self.mpr select
    have found : GuardAnchorPolarity.Orientable (odd,ns) := by
      change GuardAnchorPolarity.Orientable (odd,selected ns a) at oriented
      simpa only [every] using oriented
    exact GuardAnchorPolarity.Examples.triangle_has_no_orientation found

theorem independent_pair_uses_no_triangles :
    (bans (prepare (([] : CNF Nat),[0,1]))).map List.length = [2,2] := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector.Examples
