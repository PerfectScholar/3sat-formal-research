import ResidualNAEQuadraticCliqueTripleRewriteEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 9200000
set_option maxRecDepth 42000

private def ports : Ports := (0,1,2)

private def star (v : Nat) : List Coupling := [((0,v),1),((1,v),1),((2,v),1)]

theorem unit_star_profile : profile 20 ports (star 3) = some (-3,-1,-1,-1) := by
  decide +kernel

theorem unit_star_needs_scaling : ¬ ∃ c, values c = (-3,-1,-1,-1) := by
  have parity : UniformParity (-3,-1,-1,-1) := by norm_num [UniformParity]
  intro witness
  have h := (integral_iff _ parity).mp witness
  exact (show integral (-3,-1,-1,-1) ≠ true by decide) h

theorem two_half_integral_profiles_cancel :
    scale (sumProfiles (menus (records 20 ports (star 3 ++ star 4)))) = 1 ∧
    rawRewrite 20 ports (-6,star 3 ++ star 4) = (-3,[((0,1),-1),((0,2),-1),((1,2),-1)]) := by
  decide +kernel

private def denseWing (v w : Nat) (flipped : Option Nat) : List Coupling :=
  let sign (x : Nat) : Int := if some x == flipped then -1 else 1
  [((0,v),sign 0),((1,v),sign 1),((2,v),sign 2),((0,w),sign 0),((1,w),sign 1),((2,w),sign 2),((v,w),1)]

private def dense : List Coupling :=
  [((0,1),1),((0,2),1),((1,2),1)] ++ denseWing 3 4 none ++ denseWing 5 6 (some 0)

private def rawSat : CNF Nat :=
  (star 3 ++ star 4).flatMap (fun r =>
    let a : Clause Nat := [(r.1.1,true),(r.1.2,true),(100,true)]
    let b : Clause Nat := [(r.1.1,true),(r.1.2,true),(100,false)]
    [a,a.map flipLiteral,b,b.map flipLiteral])

#guard PairBoundary.Summary.run 30 (-7,dense) = none ∧ run 30 (-7,dense) = some true
#guard next 30 (-7,dense) = some (-3,[((0,1),1),((0,2),1),((1,2),-1)])
#guard solve rawSat = some true

#eval (dense.length,(next 30 (-7,dense)).map (·.2.length),run 30 (-7,dense),solve rawSat)

#print axioms unit_star_profile
#print axioms unit_star_needs_scaling
#print axioms two_half_integral_profiles_cancel

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary.Controls
