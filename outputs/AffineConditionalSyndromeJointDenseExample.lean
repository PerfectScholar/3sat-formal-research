import AffineConditionalSyndromeJointDenseNative
import AffineConditionalSyndromeRePairExample

namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.BitString

def tetraState : Instance := RePair.close (RePair.staged RePair.tetra)

theorem tetra_joint_test : recognizes tetraState.1.length tetraState.2 = true := by
  decide +kernel

theorem tetra_whole_affine (z : Word tetraState.1.length) :
    z ∈ choices tetraState.1.length tetraState.2 ↔
      z + (tetraState.2.map (ofList tetraState.1.length ∘ DensePair.anchor)).sum ∈
        span tetraState.1.length (bases (normalized tetraState.1.length tetraState.2)).flatten :=
  joint_cover tetra_joint_test z

theorem tetra_without_table : ask tetraState = some true ∧ probeCap 0 RePair.tetra = some true := by
  decide +kernel

def half : Options := [[false,false,false], [true,false,false], [false,true,false], [false,false,true]]

def boundaryCase : Instance := ([true,true,true], [half,half])

theorem equality_tests :
    let xs := normalized boundaryCase.1.length boundaryCase.2
    redundant (bases xs) = true ∧ expense xs = 2 ^ rankTotal xs ∧
      recognizes boundaryCase.1.length boundaryCase.2 = false := by
  decide +kernel

theorem equality_has_hole :
    inSpan (bases (normalized boundaryCase.1.length boundaryCase.2)).flatten boundaryCase.1 = true ∧
      run 8 boundaryCase.1 boundaryCase.2 = some false := by
  decide +kernel

theorem certified_outside_affine_span : ask ([true], [[[false]], [[false]]]) = some false := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
