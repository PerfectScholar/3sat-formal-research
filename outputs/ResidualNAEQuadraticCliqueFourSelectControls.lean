import ResidualNAEQuadraticCliqueFourSelectSolveNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select.Controls

set_option maxHeartbeats 13000000
set_option maxRecDepth 55000

private def ports : Ports := (0,1,2,3)

private def wing (u v : Nat) (weight : Int) (flip : Bool) : List Coupling :=
  [((0,u),weight),((1,u),if flip then -weight else weight),((2,v),weight),((3,v),weight),((u,v),-5*weight)]

private def left : List Coupling := wing 4 5 1 false
private def right : List Coupling := wing 6 7 1 true
private def extra : List Coupling := wing 8 9 1 false
private def triple : List Coupling := left ++ right ++ extra

theorem incomplete_pool : quartic (pooledProfile 30 ports triple) = 4 ∧
    FourBoundary.rewriteAt 30 (-25,triple) ports = none ∧
    total price (selectedRecords (64*30) 30 ports triple) = (0,10) ∧
    (rewriteAt 30 (-25,triple) ports).map (fun e => e.2.length) = some 8 := by
  decide +kernel

private def mixed : List Coupling := left ++ extra ++ wing 10 11 2 true ++ wing 12 13 3 false

theorem multi_term_cancellation :
    ((records 60 ports mixed).map price).map Prod.fst = [4,4,-8,12] ∧
    quartic (pooledProfile 60 ports mixed) = 12 ∧
    total price (selectedRecords (64*60) 60 ports mixed) = (0,15) := by
  decide +kernel

#guard (rewriteAt 30 (-25,triple) ports).bind (BoundaryClosure.run 30) = some true
#guard (rewriteAt 30 (-26,triple) ports).bind (BoundaryClosure.run 30) = some false
#guard (next 30 (-25,triple)).isSome
#guard solve [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]] = some true

#eval (quartic (pooledProfile 30 ports triple), total price (selectedRecords (64*30) 30 ports triple),
  rewriteAt 30 (-25,triple) ports)
#eval (candidates triple).find? (fun p => (rewriteAt 30 (-25,triple) p).isSome)

#print axioms incomplete_pool
#print axioms multi_term_cancellation

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select.Controls
