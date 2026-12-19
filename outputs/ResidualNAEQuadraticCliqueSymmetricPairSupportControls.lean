import ResidualNAEQuadraticCliqueSymmetricPairSupportEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open Iteration (Feasible)

set_option maxRecDepth 2400
set_option maxHeartbeats 1900000

private def roster : List Key := [(0,1),(2,3),(4,5)]

private def pathRows : List Coupling :=
  [((0,1),-2),((2,3),-2),((4,5),-2),((0,2),3),((1,3),3),((2,4),3),((3,5),3)]

private def path (t : Int) : Energy := (t,pathRows)

private def weakRows : List Coupling :=
  [((0,1),-1),((2,3),-1),((0,2),7),((1,3),7),((0,3),-7),((1,2),-7)]

private def triangleRows : List Coupling := pathRows ++ [((0,4),3),((1,5),3)]

private def pathOut (t : Int) : Energy := (t,[((0,2),6),((2,4),6)])

theorem shared_budget_path :
    loadCheck pathRows roster = false ∧ supportCheck pathRows roster = true ∧
    recognize (path (-18)) = none ∧
    recognizeBySupport (path (-18)) = some (pathOut (-12)) ∧
    recognizeBySupport (path (-19)) = some (pathOut (-13)) := by decide

theorem weak_budget_control :
    supportCheck weakRows [(0,1),(2,3)] = false ∧
    validateWith supportCheck (Budget.normalize (-3,weakRows)) [(0,1),(2,3)] = none := by decide

theorem frustrated_triangle_control :
    supportCheck triangleRows roster = false ∧
    ∀ a : Nat → Bool, 0 ≤ defectEnergy triangleRows roster a := by
  refine ⟨by decide,?_⟩
  intro a
  let x := difference a (0,1)
  let y := difference a (2,3)
  let z := difference a (4,5)
  change 0 ≤ (4*x^2+(4*y^2+(4*z^2+0))) + (6*x*y+(6*x*z+(6*y*z+0)))
  nlinarith only [sq_nonneg (x+y+z),sq_nonneg x,sq_nonneg y,sq_nonneg z]

#eval ((recognize (path (-18))).isNone,
  (recognizeBySupport (path (-18))).bind Iteration.terminal,
  (recognizeBySupport (path (-19))).bind Iteration.terminal,
  supportCheck weakRows [(0,1),(2,3)],supportCheck triangleRows roster)

#print axioms shared_budget_path
#print axioms weak_budget_control
#print axioms frustrated_triangle_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
