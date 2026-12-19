import ResidualNAEQuadraticCliqueBoundaryClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.BoundaryClosure.Controls

set_option maxHeartbeats 10500000
set_option maxRecDepth 44000

open TripleBoundary (profile scale)

private def unitStar : List Coupling := [((0,3),1),((1,3),1),((2,3),1)]

theorem doubled_bound_is_attained :
    profile 20 (0,1,2) unitStar = some (-3,-1,-1,-1) ∧
    scale (-3,-1,-1,-1) = 2 ∧ Budget.mass (TripleBoundary.emit (0,1,2) (-3,-1,-1,-1)) = 2*Budget.edgeMass unitStar := by
  decide +kernel

private def wing (v w : Nat) (flipped : Option Nat) (middle : Int) : List Coupling :=
  let sign (x : Nat) : Int := if some x == flipped then -1 else 1
  [((0,v),sign 0),((1,v),sign 1),((2,v),sign 2),((0,w),sign 0),((1,w),sign 1),((2,w),sign 2),((v,w),middle)]

private def one : List Coupling :=
  [((0,1),1),((0,2),1),((1,2),1)] ++ wing 3 4 none 2 ++ wing 5 6 (some 0) 1

private def shared : List Coupling :=
  let rename (v : Nat) := if v == 0 then 0 else v+6
  one ++ one.map (fun r => ((rename r.1.1,rename r.1.2),r.2))

private def states (e : Energy) (rounds : Nat) : List ScanState :=
  (List.range rounds).scanl (fun s _ => advance 30 s) (start e)

private def trace (ss : List ScanState) : List (Int × Nat × Bool) :=
  ss.map (fun s => (s.1.1,s.1.2.length,s.2))

#eval trace (states (-8,one) 4)
#eval let e : Energy := (-16,shared)
  let ss := states e 6
  (TripleBoundary.run 30 e,trace ss,PairBoundary.run 30 (ss.getLastD (start e)).1)

#guard solve [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]] = some true

#print axioms doubled_bound_is_attained

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.BoundaryClosure.Controls
