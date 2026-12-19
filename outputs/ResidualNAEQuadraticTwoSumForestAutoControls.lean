import ResidualNAEQuadraticTwoSumForestAutoEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

private def twin (i : Nat) : Key := (2*i,2*i+1)
private def roster (n : Nat) : List Key := (List.range n).map twin
private def zero : Layout := ([],(0,0,0))

private def linked (p q : Key) (w : Int) : List Coupling :=
  [uniformRow w (p.1,q.1),uniformRow w (p.2,q.2)]

private def star (center leaf : Int) : List Coupling :=
  uniformRow center (twin 0) :: ((List.range 5).map (fun i => uniformRow leaf (twin (i+1))) ++
    (List.range 5).flatMap (fun i => linked (twin 0) (twin (i+1)) ((i : Int)+1)))

private def shuffled : List Key := ([3,0,5,1,4,2] : List Nat).map twin

private def secondAnchorRows : List Coupling :=
  linked (twin 0) (twin 1) 1 ++ linked (twin 0) (twin 2) 1 ++ linked (twin 1) (twin 2) 1 ++
    (List.range 3).flatMap (fun i => linked (twin 0) (twin (i+3)) 1 ++ linked (twin 1) (twin (i+6)) 1)

theorem shared_vote_eliminates_disjoint_spokes :
    (Sparse.classify secondAnchorRows (roster 9) (twin 0) 1 []).length = 6 ∧
    (Sparse.classify secondAnchorRows (roster 9) (twin 1) 1 []).length = 6 ∧
    recoverSide secondAnchorRows (roster 9) (twin 0) (twin 1) 1 [] = roster 3 := by decide

private def cycle : List Coupling := (List.range 4).flatMap fun i => linked (twin i) (twin ((i+1)%4)) 1

theorem cycle_has_no_first_leaf : peelOrder (Sparse.adjacency cycle zero) (roster 4) = none := by decide

private def dense : List Coupling := (roster 8).map (uniformRow (-10)) ++
  (pairs (List.range 8)).flatMap fun p =>
    if p.2 < 4 then linked (twin p.1) (twin p.2) (if p.1 = 0 then 3 else 1)
    else if 4 ≤ p.1 then linked (twin p.1) (twin p.2) 2 else []

#eval do
  let es := star (-5) (-5)
  let result := discover es shuffled
  let rebuilt := result.map (fun (r : Recovered) => synthesize (Sparse.adjacency es r.1) r.2)
  let safe := [-1,0].map (autoSolve es shuffled)
  let heavy := [-5,-4].map (autoSolve (star (-1) (-3)) shuffled)
  unless (rebuilt.map List.length) == some 11 && safe == [some false,some true] && heavy == [some false,some true] do
    throw (IO.userError "unexpected automatic star result")
  IO.println (result,rebuilt,safe,heavy)
  let short := (recognizeForest (-60,es)).map fun (q : Energy) => (q.1,q.2.length)
  unless short == some (-30,5) do
    throw (IO.userError "unexpected automatic contraction")
  IO.println (es.length,short)

#eval do
  let result := discover dense (roster 8)
  match result with
  | none => throw (IO.userError "two dense classes need a recovered baseline")
  | some (l,order) =>
    unless 2 < l.1.length && order.length == 8 do
      throw (IO.userError "expected the two-anchor route")
    let code := synthesize (Sparse.adjacency dense l) order
    unless solve dense l (code.filterMap id) code (-1) == some false do
      throw (IO.userError "reconstructed dense certificate was not accepted")
    IO.println (l,order,code)

#print axioms shared_vote_eliminates_disjoint_spokes
#print axioms cycle_has_no_first_leaf

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
