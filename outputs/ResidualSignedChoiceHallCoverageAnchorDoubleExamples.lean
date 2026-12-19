import ResidualSignedChoiceHallCoverageAnchorDoubleNative

/-! Two-pivot refutations can shorten a ternary core even when no one-pivot phase can start. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases

open Cslib.Logic.PL

def cube (last : Bool) : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,last)]]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem cube_comparison :
    extract (cube false) = [] ∧ extract (cube true) = [] ∧
    decidePrepared (reduce (cube false)) = some true ∧
    decidePrepared (reduce (cube true)) = some false := by
  decide +kernel

def cubeQuery (last : Bool) : SignQuery :=
  (List.range 11,List.range 11,
   [([0,3,4,5,6],[0,7,8,9,10]),([1,3,4,7,8],[1,5,6,9,10]),
    (if last then [2,3,5,7,9] else [2,3,5,7,9,10],
     if last then [2,4,6,8,10] else [2,4,6,8])])

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem cube_query_comparison :
    SharedPhases.attempt (cubeQuery false) = none ∧
    SharedPhases.attempt (cubeQuery true) = none ∧
    attempt (cubeQuery false) = some true ∧
    attempt (cubeQuery true) = some false := by
  decide +kernel

def nae : CNF Nat := [[(0,false),(1,false),(2,false)],[(0,true),(1,true),(2,true)]]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem seeded_without_refutation :
    (reports nae).any (fun r => !r.2.1.isEmpty) = true ∧ learned nae = [] ∧
    decidePrepared (reduce nae) = none := by
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
