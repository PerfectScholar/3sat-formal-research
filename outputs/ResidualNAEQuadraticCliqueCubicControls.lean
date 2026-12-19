import ResidualNAEQuadraticCliqueCubicNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Cubic.Controls

open Iteration (Feasible)

set_option maxHeartbeats 4600000

private def star (w : Int) : Energy := (-3*w,[((0,1),w),((0,2),w),((0,3),w)])

private def cubeRows : List Coupling :=
  [((0,1),2),((0,2),2),((0,4),2),((1,3),2),((1,5),2),((2,3),2),
    ((2,6),2),((3,7),2),((4,5),2),((4,6),2),((5,7),2),((6,7),2)]

private def cube (target : Int) : Energy := (target,cubeRows)

private def petersen : Energy :=
  (-18,[((0,1),2),((1,2),2),((2,3),2),((3,4),2),((0,4),2),((5,7),2),((7,9),2),((6,9),2),
    ((6,8),2),((5,8),2),((0,5),2),((1,6),2),((2,7),2),((3,8),2),((4,9),2)])

private def fourCubic : Energy := (FourBoundary.Closure.intermediateWith next petersen 4).1

theorem four_cubic_steps_preserve : Feasible fourCubic ↔ Feasible petersen :=
  (FourBoundary.Closure.intermediate_with_properties (fun hit => (next_properties hit).1) petersen 4).feasible

private def readStep (e : Energy) := (rewriteAt e 0).map fun r =>
  ((TripleBoundary.scale (table (frame (spokes 0 e.2)))),e.2.length,r.2.length,
    (liveNames e.2).length,(liveNames r.2).length)

theorem tested_step_preserves {target : Int} {r : Energy} (hit : rewriteAt (cube target) 0 = some r) :
    Feasible r ↔ Feasible (cube target) := (rewrite_properties hit).1.feasible

#guard readStep (star 1) == some (2,3,3,4,3)
#guard readStep (star 2) == some (1,3,3,4,3)
#guard readStep (cube (-24)) == some (1,12,12,8,7)
#guard Closure.run 24 (cube (-24)) = some true
#guard Closure.run 24 (cube (-25)) = some false
#guard (fourCubic.1,fourCubic.2.length,(liveNames fourCubic.2).length) == (-6,15,6)
#guard (next fourCubic).isNone
#guard fourCubic.2.all (fun r =>
  r.2 == (if r.1 == (1,6) || r.1 == (3,4) || r.1 == (5,7) then 2 else -1))

#eval (readStep (star 1),readStep (star 2),readStep (cube (-24)),
  (Closure.close 24 (cube (-24))).2.length)

#eval fourCubic

#print axioms tested_step_preserves
#print axioms four_cubic_steps_preserve

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Cubic.Controls
