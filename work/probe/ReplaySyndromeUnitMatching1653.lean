import AffineConditionalSyndromeUnitMatchingNative
import AffineConditionalSyndromeUnitMatchingClique

namespace BooleanWitnessAlgebra.Conditional.Syndrome.UnitMatching.Replay

open Cslib Cslib.BitString
open SharedTree.Clique (blocks edge)

set_option maxHeartbeats 5200000
set_option maxRecDepth 18000

private abbrev col := @edge 3

def triangle : Bits := listXor 9 [col 0 1,col 1 2,col 2 0]
def crowded : Bits := listXor 9 [col 0 0,col 1 1,col 2 2,col 0 1]
def asymmetric : Bits := [false,true,false,false,false,false,false,false,false]

def multi : Instance :=
  ([true,true],[[[false,false],[true,false],[false,true],[true,true]]])

theorem nonzero_targets :
    attemptInBasis (triangle,blocks 3) = some true ∧
    attemptInBasis (crowded,blocks 3) = some false ∧
    attemptInBasis (asymmetric,blocks 3) = some false := by
  decide +kernel

private def spanPass (q : Instance) : Bool :=
  let norm := BasisComponents.normalize q
  inSpan (BasisComponents.basis norm) norm.1

theorem negative_controls :
    spanPass (crowded,blocks 3) = true ∧
    spanPass (asymmetric,blocks 3) = false ∧
    spanPass multi = true ∧ attemptInBasis multi = none := by
  decide +kernel

#eval attemptInBasis (triangle,blocks 3)
#eval attemptInBasis (crowded,blocks 3)
#eval attemptInBasis (asymmetric,blocks 3)
#eval attemptInBasis multi

end BooleanWitnessAlgebra.Conditional.Syndrome.UnitMatching.Replay
