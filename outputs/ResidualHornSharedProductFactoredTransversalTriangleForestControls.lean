import ResidualHornSharedProductFactoredTransversalTriangleForestDecision

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 3600000

private def twoRows : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)]]

private def boundaryEdges : Fans.Graph := [(1,6),(2,6),(4,6),(5,6)]

private def coupled : Fans.Graph := (0,3)::boundaryEdges

private def pair : Plan := [(0,some 1),(1,none)]

private def splitRoots : Plan := [(0,none),(1,none)]

theorem coupling_changes_exterior_extension :
    attempt ((twoRows,boundaryEdges),splitRoots) [(6,true)] = some true ∧
    attempt ((twoRows,coupled),pair) [(6,true)] = some false ∧
    attempt ((twoRows,coupled),pair) [(7,true)] = some true := ⟨rfl,rfl,rfl⟩

theorem invalid_plan_declines :
    attempt ((twoRows,coupled),splitRoots) [(6,true)] = none ∧
    attempt ((twoRows,coupled),[(0,some 1),(1,some 2),(2,none)]) [] = none ∧
    attempt ((twoRows,coupled),pair.reverse) [(7,true)] = none := ⟨rfl,rfl,rfl⟩

theorem encoded_connected_pair_accepts :
    decideSource twoRows [(1,some 2),(2,none)] [(1,true)] = some true := rfl

theorem surviving_parity_still_checked :
    attempt ((twoRows,coupled),pair) [] = some true ∧
    decide ((twoRows,coupled),pair) [] = some false := ⟨rfl,rfl⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest
