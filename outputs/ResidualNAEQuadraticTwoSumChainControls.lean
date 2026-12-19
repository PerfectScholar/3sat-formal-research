import ResidualNAEQuadraticTwoSumChainQuotient
import ResidualNAEQuadraticTwoSumChainBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

private def twin (i : Nat) : Key := (2*i,2*i+1)
private def roster (n : Nat) : List Key := (List.range n).map twin

private def linkedRows (w : Int) (p q : Key) : List Coupling :=
  [uniformRow w (p.1,q.1),uniformRow w (p.2,q.2)]

private def examplePath (n : Nat) (special : Int) : List Coupling :=
  (roster n).map (uniformRow (-1)) ++
    (List.range (n-1)).flatMap fun i => linkedRows (if i = n/2 then special else 1) (twin i) (twin (i+1))

private def pathLayout : Layout := ([twin 0,twin 2,twin 4,twin 6,twin 8],(0,0,0))

private def scrambled := ([0,2,4,6,8,1,3,5,7] : List Nat).map twin

theorem supplied_order_validates :
    orderCheck scrambled (roster 9) = true ∧
      pathFit (examplePath 9 2) pathLayout (roster 9) = true ∧
      pathFit (examplePath 9 3) pathLayout (roster 9) = true ∧
      pathFit (examplePath 9 2) pathLayout scrambled = false := by decide

theorem nine_keys_outside_matching : ¬ ∃ l, Match.DegreeOne (examplePath 9 2) (roster 9) l := by
  have each : (roster 9).all (fun p => decide ((support (examplePath 9 2) (roster 9) p).length ≤ 2)) =
      true := by decide
  exact sparse_support_outside_matching (by decide) (by decide)
    (fun p h => of_decide_eq_true (List.all_eq_true.mp each p h)) (by decide)

theorem weak_witness :
    defectEnergy (examplePath 9 3) (roster 9) (fun i => ([8,11] : List Nat).contains i) = -2 := by decide

private def denseWeight (p : Key) : Int :=
  let base : Int := if p.2 < 4 then 16 else if 4 ≤ p.1 then 48 else 64
  base + if p.2 = p.1+4 then ([-1,-2,-3,6] : List Int)[p.1]?.getD 0 else 0

private def dense :=
  (roster 8).map (uniformRow (-80)) ++
    (pairs (List.range 8)).flatMap fun p => linkedRows (denseWeight p) (twin p.1) (twin p.2)

private def denseLayout : Layout := (roster 4,(16,48,64))
private def denseOrder := ([0,4,1,5,2,6,3,7] : List Nat).map twin

private def demo (es : List Coupling) (l : Layout) (ps qs : List Key) (ts : List Int) :=
  ((compiled es l qs).length,ts.map (decideOrdered es l ps qs))

private def contract (es : List Coupling) (l : Layout) (order : List Key) (t : Int) :=
  (recognizePath l order (t,es)).map (fun q => (q.1,q.2.length,Iteration.terminalWithin 9 q))

#eval demo (examplePath 9 2) pathLayout scrambled (roster 9) [-1,0]
#eval demo (examplePath 9 3) pathLayout scrambled (roster 9) [-3,-2]
#eval demo dense denseLayout (roster 8) denseOrder [-1,0]

#eval ((examplePath 9 2).length,
  contract (examplePath 9 2) pathLayout (roster 9) (-27),
  contract (examplePath 9 2) pathLayout (roster 9) (-28),
  contract (examplePath 9 3) pathLayout (roster 9) (-27))

#print axioms supplied_order_validates
#print axioms nine_keys_outside_matching
#print axioms weak_witness

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain
