import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsSource

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

open Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

def freeLast : Rows := [(List.replicate 6 1,0)]

theorem five_coordinates_covered : cubeTest 6 freeLast (List.range 5)=true := by decide +kernel

theorem five_cube_coverage : BooleanCoverage 6 freeLast (List.range 5) :=
  (cube_test_exact _ _ _).mp five_coordinates_covered |>.2

theorem sixth_coordinate_fails : directionTest 6 freeLast (List.range 6)=false := by decide +kernel

theorem singleton_passes (i : Nat) (hi : i<3) : cubeTest 3 denseJoint [i]=true := by
  interval_cases i <;> decide +kernel

theorem zero_pair_obstruction : obstruction 3 denseJoint [0,1]=some ([0,1],none) := by decide +kernel

theorem unit_pair_obstruction : obstruction 3 denseJoint [1,2]=some ([1,2],some 1) := by decide +kernel

theorem greedy_obstruction : obstruction 3 denseJoint [0,1,2]=some ([1,2],some 1) := by decide +kernel

theorem source_joint_coordinates : names jointGap=[0,1,2] := by decide +kernel

theorem source_joint_rows : Precision.compile jointGap=denseJoint := by decide +kernel

theorem joint_learn_new : sourceDenials jointGap [0,1]=[[(0,true),(1,true)],[(0,false),(1,false)]] := by decide +kernel

theorem greedy_learns_other : learnDenials jointGap=[[(1,false),(2,true)],[(1,true),(2,false)]] := by decide +kernel

theorem new_denial_not_parity_consequence :
    (integerBoard 3 denseJoint).Holds evenPattern∧(sourceDenials jointGap [0,1]).eval evenPattern=false := by
  refine ⟨joint_even_board,?_⟩
  rw [joint_learn_new]
  decide

theorem greedy_even_still_alive : (learnDenials jointGap).eval evenPattern=true := by
  rw [greedy_learns_other]
  decide

theorem invalid_no_obstruction : obstruction 3 denseJoint [3]=none := by decide +kernel

#print axioms five_coordinates_covered
#print axioms five_cube_coverage
#print axioms sixth_coordinate_fails
#print axioms singleton_passes
#print axioms zero_pair_obstruction
#print axioms unit_pair_obstruction
#print axioms greedy_obstruction
#print axioms source_joint_coordinates
#print axioms source_joint_rows
#print axioms joint_learn_new
#print axioms greedy_learns_other
#print axioms new_denial_not_parity_consequence
#print axioms greedy_even_still_alive
#print axioms invalid_no_obstruction

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

