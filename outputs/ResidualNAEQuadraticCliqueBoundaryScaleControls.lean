import ResidualNAEQuadraticCliqueBoundaryClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.BoundaryClosure.Controls

set_option maxHeartbeats 8500000
set_option maxRecDepth 42000

open TripleBoundary (pooledProfile scale rewriteAt)

private def starWithEdge : Energy := (0,[((0,3),1),((1,3),1),((2,3),1),((0,1),-1)])

private def starImage : Energy := (3,[((0,1),-3),((0,2),-1),((1,2),-1)])

theorem accepted_doubling_attains_bound :
    scale (pooledProfile 20 (0,1,2) starWithEdge.2) = 2 ∧
    rewriteAt 20 starWithEdge (0,1,2) = some starImage ∧ Budget.mass starImage = 2*Budget.mass starWithEdge := by
  decide +kernel

private def wing (v w : Nat) (flipped : Option Nat) (middle : Int) : List Coupling :=
  let sign (x : Nat) : Int := if some x == flipped then -1 else 1
  [((0,v),sign 0),((1,v),sign 1),((2,v),sign 2),((0,w),sign 0),((1,w),sign 1),((2,w),sign 2),((v,w),middle)]

private def one : List Coupling :=
  [((0,1),1),((0,2),1),((1,2),1)] ++ wing 3 4 none 2 ++ wing 5 6 (some 0) 1

private def shared : Energy :=
  let rename (v : Nat) := if v == 0 then 0 else v+6
  (-16,one ++ one.map (fun r => ((rename r.1.1,rename r.1.2),r.2)))

private def twoChoices :=
  let first := rewriteAt 30 shared (0,1,2)
  let second := first.bind (fun r => rewriteAt 30 r (0,7,8))
  (scale (pooledProfile 30 (0,1,2) shared.2),scale (pooledProfile 30 (0,7,8) shared.2),
    first.map (fun r => (r.2.length,scale (pooledProfile 30 (0,7,8) r.2))),second.map (fun r => r.2.length))

#guard twoChoices = (2,2,some (20,1),some 3)
#eval twoChoices

#guard solve [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]] = some true

#print axioms accepted_doubling_attains_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.BoundaryClosure.Controls
