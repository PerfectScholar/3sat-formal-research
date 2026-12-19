import ResidualNAEQuadraticTwoSumSparseEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

private def twin (i : Nat) : Key := (2*i,2*i+1)
private def roster (n : Nat) : List Key := (List.range n).map twin
private def scrambled : List Key := ([0,2,4,6,8,1,3,5,7] : List Nat).map twin

private def linkedRows (w : Int) (p q : Key) : List Coupling :=
  [uniformRow w (p.1,q.1),uniformRow w (p.2,q.2)]

private def ring (closingWeight : Int) : List Coupling :=
  (roster 9).map (uniformRow (-1)) ++
    (List.range 8).flatMap (fun i => linkedRows 1 (twin i) (twin (i+1))) ++
    linkedRows closingWeight (twin 0) (twin 8)

private def denseWeight (p : Key) : Int :=
  if p.2 < 3 then (if p == (0,2) then 4 else 2) else if 3 ≤ p.1 then 3 else 4

private def dense := (roster 6).map (uniformRow (-3)) ++
  (pairs (List.range 6)).flatMap fun p => linkedRows (denseWeight p) (twin p.1) (twin p.2)

private def showPlan (es : List Coupling) (ps : List Key) : Option (Layout × Cycle.Plan) :=
  (discover 2 es ps).map (fun l => (l,order (adjacency es l) ps))

private def contract (es : List Coupling) (t : Int) :=
  (recognizeSparse (t,es)).map (fun q => (q.2.length,Iteration.terminalWithin 9 q))

private def largeWeight (p : Key) : Int :=
  let near := p.2 = p.1+1 ∨ p.2 = p.1+4
  if p.2 < 5 then (if near then 2 else 1) else (if near then 1 else 2)

private def large := (roster 10).map (uniformRow (-3)) ++
  (pairs (List.range 10)).flatMap fun p =>
    if p.1 < 5 ∧ 5 ≤ p.2 then [] else linkedRows (largeWeight p) (twin p.1) (twin p.2)

theorem anchor_repairs_two_keys :
    classify large (roster 10) (twin 0) 1 [twin 1,twin 4] = roster 5 ∧
    degreeCheck 2 large (roster 10) (roster 5,(1,2,0)) = true := by decide

private def pathEdge (p q : Key) : Bool := (p.1+2 == q.1) || (q.1+2 == p.1)

theorem path_grows_at_both_ends : order pathEdge
    (([2,1,0,3,4] : List Nat).map twin) = [roster 5] := by decide

#eval do
  let mild := ring 2
  let strong := ring 3
  let plan := showPlan mild scrambled
  let cutoffs := ([-1,0].map (solve mild scrambled),[-3,-2].map (solve strong scrambled))
  unless plan.map (fun (p : Layout × Cycle.Plan) => p.2.map List.length) == some [9] &&
      cutoffs == ([some false,some true],[some false,some true]) do
    throw (IO.userError "unexpected scrambled ring result")
  IO.println (plan,cutoffs)

#eval do
  let blocks := showPlan dense (roster 6)
  let costs := [-3,-2].map (solve dense (roster 6))
  unless blocks.map (fun (p : Layout × Cycle.Plan) => p.2.map List.length) == some [3,3] &&
      costs == [some false,some true] do
    throw (IO.userError "unexpected result for two triangle blocks")
  IO.println (blocks,costs)

#eval do
  let reduced := (contract (ring 2) (-25),contract (ring 2) (-26),contract (ring 3) (-25))
  unless reduced == (some (9,some true),some (9,some false),none) do
    throw (IO.userError "unexpected ring contraction")
  IO.println ((ring 2).length,reduced)

#eval do
  let anchored := showPlan large (roster 10)
  unless anchored.map (fun (p : Layout × Cycle.Plan) => (p.1.1.length,p.2.map List.length)) == some (5,[5,5]) do
    throw (IO.userError "unexpected result for the two large sides")
  IO.println anchored

#print axioms anchor_repairs_two_keys
#print axioms path_grows_at_both_ends

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
