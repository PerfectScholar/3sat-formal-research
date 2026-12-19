import ResidualNAEQuadraticCliqueFourRewriteEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Controls

set_option maxHeartbeats 11000000
set_option maxRecDepth 44000

private def ports : Ports := (0,1,2,3)

private def wing (u v : Nat) (flip : Bool) : List Coupling :=
  [((0,u),1),((1,u),if flip then -1 else 1),((2,v),1),((3,v),1),((u,v),-5)]

private def left : List Coupling := wing 4 5 false
private def right : List Coupling := wing 6 7 true
private def joint : List Coupling := left ++ right

theorem opposite_quartics :
    (profile 30 ports left).map quartic = some 4 ∧ (profile 30 ports right).map quartic = some (-4) := by
  decide +kernel

theorem separate_refusal_joint_rewrite :
    rewriteAt 30 (-9,left) ports = none ∧ rewriteAt 30 (-9,right) ports = none ∧
    quartic (pooledProfile 30 ports joint) = 0 ∧ scale (pooledProfile 30 ports joint) = 1 ∧
    rewriteAt 30 (-16,joint) ports = some (-3,[((0,2),-1),((0,3),-1),((2,3),-1)]) := by
  decide +kernel

private def withBoundary : List Coupling := [((0,1),-1),((0,2),-1),((0,3),-1)] ++ joint

#guard next 30 (-19,withBoundary) = some (-6,[((0,1),-1),((0,2),-2),((0,3),-2),((2,3),-1)])
#guard follow 30 (-19,withBoundary) = some true ∧ follow 30 (-20,withBoundary) = some false
#guard solve [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]] = some true

#eval ((profile 30 ports left).map quartic,(profile 30 ports right).map quartic,
  quartic (pooledProfile 30 ports joint),rewriteAt 30 (-16,joint) ports)

#print axioms opposite_quartics
#print axioms separate_refusal_joint_rewrite

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Controls
