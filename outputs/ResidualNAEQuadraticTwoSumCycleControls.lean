import ResidualNAEQuadraticTwoSumCycleEntry
import ResidualNAEQuadraticTwoSumChainBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

private def twin (i : Nat) : Key := (2*i,2*i+1)
private def roster (n : Nat) : List Key := (List.range n).map twin

private def linkedRows (w : Int) (p q : Key) : List Coupling :=
  [uniformRow w (p.1,q.1),uniformRow w (p.2,q.2)]

private def ringRows (n : Nat) (closingWeight : Int) : List Coupling :=
  (roster n).map (uniformRow (-1)) ++
    (List.range (n-1)).flatMap (fun i => linkedRows 1 (twin i) (twin (i+1))) ++
    linkedRows closingWeight (twin 0) (twin (n-1))

private def zeroLayout : Layout := ([],(0,0,0))
private def cycleNine : Plan := [roster 9]

theorem closure_requires_cycle_check :
    Chain.pathFit (ringRows 9 3) zeroLayout (roster 9) = false ∧
      check (ringRows 9 3) zeroLayout cycleNine = true := by decide

theorem sparse_ring_outside_matching : ¬ ∃ l, Match.DegreeOne (ringRows 9 2) (roster 9) l := by
  have each : (roster 9).all (fun p => decide ((Chain.support (ringRows 9 2) (roster 9) p).length ≤ 2)) =
      true := by decide
  exact Chain.sparse_support_outside_matching (by decide) (by decide)
    (fun p h => of_decide_eq_true (List.all_eq_true.mp each p h)) (by decide)

theorem stronger_closure_witness :
    defectEnergy (ringRows 9 3) (roster 9) (fun i => ([0,17] : List Nat).contains i) = -2 := by decide

private def triangles : Plan := [[twin 0,twin 1,twin 2],[twin 3,twin 4,twin 5]]
private def denseLayout : Layout := (roster 3,(1,2,4))

private def denseWeight (p : Key) : Int :=
  if p.2 < 3 then (if p == (0,2) then 4 else 2) else if 3 ≤ p.1 then 3 else 4

private def dense :=
  (roster 6).map (uniformRow (-3)) ++
    (pairs (List.range 6)).flatMap fun p => linkedRows (denseWeight p) (twin p.1) (twin p.2)

theorem local_minima_miss_global_negative :
    (triangles.all fun ps => (offers dense denseLayout ps).all (fun o => decide (0 ≤ o.2))) = true ∧
      defectEnergy dense (roster 6) (fun i => ([0,2,4,7,9,11] : List Nat).contains i) = -2 := by decide

theorem cross_contamination_rejected :
    check (uniformRow 1 ((twin 0).1,(twin 3).1) :: dense) denseLayout triangles = false := by decide

private def replay (es : List Coupling) (l : Layout) (cs : Plan) (ts : List Int) :=
  ((compiled es l cs).length,ts.map (decidePlan es l cs))

private def contract (es : List Coupling) (t : Int) :=
  (recognizePlan zeroLayout cycleNine (t,es)).map (fun q => (q.1,q.2.length,Iteration.terminalWithin 9 q))

#eval replay (ringRows 9 2) zeroLayout cycleNine [-1,0]
#eval replay (ringRows 9 3) zeroLayout cycleNine [-3,-2]
#eval replay dense denseLayout triangles [-3,-2]
#eval ((ringRows 9 2).length,contract (ringRows 9 2) (-25),contract (ringRows 9 2) (-26),
  contract (ringRows 9 3) (-25))

#print axioms closure_requires_cycle_check
#print axioms sparse_ring_outside_matching
#print axioms stronger_closure_witness
#print axioms local_minima_miss_global_negative
#print axioms cross_contamination_rejected

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle
