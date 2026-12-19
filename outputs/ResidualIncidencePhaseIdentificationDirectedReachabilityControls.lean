import ResidualIncidencePhaseIdentificationDirectedReachabilityEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 2200000

def bent : Rows := [[(0,false),(2,true)],[(2,false),(1,true)]]

theorem smaller_names_miss_parent :
    Directed.plan bent = [(0,2,false)] ∧ anyCandidate bent 0 1 = none := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),by decide +kernel⟩

theorem actual_graph_uses_larger_parent :
    roots (discover bent).1 (discover bent).2 = [0] ∧
      schedule bent = [(0,2,false),(2,1,false)] ∧ batch bent = [] := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

def names : List Nat := [0,1,2,3,4]

def arrows : List Rule := [(0,2,false),(1,2,true),(2,3,false),(3,2,true),(3,4,false)]

private theorem scope : InScope names arrows := by
  intro e used
  have h := List.all_eq_true.mp (show arrows.all
    (fun e => names.contains e.1 && names.contains e.2.1) = true by decide +kernel) e used
  simpa using h

theorem two_sources_join_one_tail :
    roots names arrows = [0,1] ∧ forest names arrows = [(0,2,false),(2,3,false),(3,4,false)] := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

theorem two_sources_need_two {starters : List Nat} (support : starters ⊆ names)
    (cover : Covers arrows names starters) : 2 ≤ starters.toFinset.card := by
  have size := roots_minimum (show names.Nodup by decide +kernel) support cover
  simpa only [two_sources_join_one_tail.1,List.length_cons,List.length_nil] using size

theorem no_four_target_schedule {other : List Rule} (inside : other ⊆ arrows)
    (apart : ∀ e ∈ other,e.1 ≠ e.2.1)
    (order : other.Pairwise (fun l r => l.1 ≠ r.2.1)) :
    (targets other).toFinset.card ≤ 3 := by
  have bound := forest_maximum (show names.Nodup by decide +kernel) scope inside apart order
  simpa only [two_sources_join_one_tail.2,List.length_cons,List.length_nil] using bound

#print axioms smaller_names_miss_parent
#print axioms actual_graph_uses_larger_parent
#print axioms two_sources_join_one_tail
#print axioms two_sources_need_two
#print axioms no_four_target_schedule

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability.Controls
