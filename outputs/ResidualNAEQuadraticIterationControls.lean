import ResidualNAEQuadraticIteration

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Iteration.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery (paired)

set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

private def patch (u v x y z w : Nat) (reverse : Bool) : CNF Nat :=
  [[(u,true),(x,true),(y,true)],[(u,true),(z,true),(w,true)],
    [(v,true),(x,true),(y,true)],[(v,true),(z,true),(w,!reverse)]]

def linked (reverse : Bool) : CNF Nat :=
  paired (patch 0 1 2 3 4 5 true ++ patch 5 6 2 3 4 7 reverse)

def forbidden : CNF Nat :=
  [[(2,true),(3,true),(4,true)],[(2,true),(3,true),(4,false)],
    [(2,true),(3,false),(4,true)],[(2,true),(3,false),(4,false)]]

def linkedUnsat : CNF Nat := linked true ++ paired forbidden

private def initial (reverse : Bool) : Energy := (compile (linked reverse)).getD (0,[])

private def info (e : Energy) :=
  (fuel e,pickCentres e.2,(advance e).map Prod.fst,terminal e)

private def comparison (reverse : Bool) :=
  let e := initial reverse
  (info e,info (tick e),info (tick (tick e)),solve (linked reverse))

#guard comparison true == ((8,some [0,1],some [0,1],none),
  (6,some [5,6],some [5,6],none),(3,none,none,some true),some true)
#guard comparison false == ((8,some [0,1],some [0,1],none),
  (6,none,none,none),(6,none,none,none),none)
#eval (comparison true,comparison false)

theorem two_rounds_accept : solve (linked true) = some true := by decide +kernel

theorem sign_change_stops_after_one : solve (linked false) = none := by decide +kernel

theorem two_rounds_reject : solve linkedUnsat = some false := by decide +kernel

private def unsatComparison :=
  let e := (compile linkedUnsat).getD (0,[])
  (info e,info (tick e),info (tick (tick e)),solve linkedUnsat)

#guard unsatComparison == ((8,some [0,1],some [0,1],none),
  (6,some [5,6],some [5,6],none),(3,none,none,some false),some false)
#eval unsatComparison

#print axioms two_rounds_accept
#print axioms sign_change_stops_after_one
#print axioms two_rounds_reject

end CanonicalResidual.NAE.QuadraticStar.Batch.Iteration.Controls
