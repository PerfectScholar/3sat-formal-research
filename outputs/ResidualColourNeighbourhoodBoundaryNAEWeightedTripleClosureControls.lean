import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleClosureNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Closure

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

theorem core_live_degree (f : WeightedFormula) (v : Nat) (live : 0<degree (core f) v) :
    4≤degree (core f) v := by
  by_contra no
  have fit : degree (core f) v≤3 := by omega
  have mem : v∈candidates (core f) := List.mem_filter.mpr
    ⟨degree_name _ _ live,decide_eq_true ⟨live,fit⟩⟩
  rw [core_fixed f] at mem
  simp at mem

theorem pending_high_degree (f : WeightedFormula) (t : Int) (ok : valid f=true)
    (pending : solveClosure f t=none) :
    ∃ v,4≤degree (core f) v := by
  have good : Good (core f) := rounds_good f _
  by_contra no
  have d : ∀ v,degree (core f) v≤2 := by
    intro v
    by_cases live : 0<degree (core f) v
    · exact (no ⟨v,core_live_degree f v live⟩).elim
    · omega
  obtain ⟨b,h⟩ := solve_complete (core f) t (fun r rm=>(good r rm).2.2) d
  simp [solveClosure,ok,h] at pending

def successiveSat : WeightedFormula :=
  [([(1,true),(3,true),(4,true)],1),
   ([(1,false),(2,true)],2),
   ([(4,false),(3,true),(2,true),(1,false)],2),
   ([(3,true),(2,false),(1,true)],2),
   ([(1,true),(3,true),(2,false)],2),
   ([(2,false),(1,true)],3),
   ([(3,false),(2,true),(1,false)],1),
   ([(1,false),(4,false),(2,true)],3)]

def successiveNo : WeightedFormula :=
  [([(3,true),(1,false),(4,false),(2,true)],2),
   ([(3,false),(2,true),(4,true),(5,true)],3),
   ([(4,true),(2,true)],1),
   ([(1,false),(4,true),(2,false),(5,false)],1),
   ([(5,true),(4,true),(2,false)],1),
   ([(1,true),(4,true),(5,false)],1),
   ([(2,true),(1,true)],3),
   ([(2,false),(4,false)],1)]

theorem successive_sat_control :
    solvePositive successiveSat 0=none ∧
      degree (start successiveSat) 4=3 ∧
      degree (tick (start successiveSat)) 3=3 ∧
      core successiveSat=[] ∧ solveClosure successiveSat 0=some true := by decide +kernel

theorem successive_no_control :
    solvePositive successiveNo 0=none ∧
      degree (tick (start successiveNo)) 1=3 ∧
      degree (tick^[3] (start successiveNo)) 4=3 ∧
      core successiveNo=[([],1)] ∧ solveClosure successiveNo 0=some false := by decide +kernel

#print axioms core_live_degree
#print axioms pending_high_degree
#print axioms successive_sat_control
#print axioms successive_no_control

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Closure

