import ResidualNAEQuadraticCliqueSymmetricPairMatrixEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.MatrixGuard

set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

private def roster : List Key := [(0,1),(2,3),(4,5)]

private def locks : List Coupling := [((0,1),-2),((2,3),-2),((4,5),-2)]

private def pathRows : List Coupling :=
  locks ++ [((0,2),3),((1,3),3),((2,4),3),((3,5),3)]

private def triangleRows : List Coupling := pathRows ++ [((0,4),3),((1,5),3)]

private def triangleOut : List Coupling := [((0,2),6),((0,4),6),((2,4),6)]

private def singularRows : List Coupling :=
  locks ++ [((0,2),4),((1,3),4),((0,4),4),((1,5),4),((2,4),4),((3,5),4)]

private def inconsistentRows : List Coupling :=
  locks ++ [((0,2),4),((1,3),4),((2,4),4),((3,5),4)]

theorem triangle_and_path :
    check triangleRows roster = true ∧ supportCheck triangleRows roster = false ∧
    check pathRows roster = false ∧ supportCheck pathRows roster = true := by decide

theorem triangle_result :
    recognizeCombined (-12,triangleRows) = some (-6,triangleOut) ∧
    recognizeCombined (-13,triangleRows) = some (-7,triangleOut) := by decide

theorem singular_blocks :
    check singularRows roster = true ∧
    check inconsistentRows [(2,3),(4,5)] = true ∧
    step inconsistentRows (0,1) [(2,3),(4,5)] = false := by decide

#eval (check triangleRows roster,supportCheck triangleRows roster,
  check pathRows roster,supportCheck pathRows roster,
  (recognizeCombined (-12,triangleRows)).bind Iteration.terminal,
  (recognizeCombined (-13,triangleRows)).bind Iteration.terminal,
  check singularRows roster,step inconsistentRows (0,1) [(2,3),(4,5)])

#print axioms triangle_and_path
#print axioms triangle_result
#print axioms singular_blocks

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.MatrixGuard
