import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsAffineOrbitCoverageNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

def zero3 : Point := [false,false,false]
def moves3 : Points := [[true,false,false],[false,true,true]]
def point111 : Point := [true,true,true]

theorem dense_chart_points :
    orbit 3 zero3 moves3=[zero3,[true,false,false],[false,true,true],point111] := by decide +kernel

theorem dense_board_shape : integerBoard 3 denseJoint=[⟨[1,2],false⟩] := by decide +kernel

theorem dense_chart_exact (a : Nat→Bool) :
    (integerBoard 3 denseJoint).Holds a↔[a 0,a 1,a 2]∈orbit 3 zero3 moves3 := by
  rw [dense_board_shape,dense_chart_points]
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [AffineSystem.Holds,AffineEquation.Holds,h1,h2,zero3,point111] <;> decide

theorem redundant_pair_covered : missingPoint 3 denseJoint [1,2] zero3 moves3=none := by decide +kernel

theorem redundant_pair_relative_exact :
    ∀ p∈orbit 3 zero3 moves3,Covered 3 denseJoint [1,2] (readPoint p) :=
  (missing_point_complete 3 denseJoint [1,2] zero3 moves3 (by
    intro i im
    simp at im
    omega)).mp redundant_pair_covered

theorem nonredundant_pair_missing : missingPoint 3 denseJoint [0,1] zero3 moves3=some point111 := by decide +kernel

theorem nonredundant_witness :
    (integerBoard 3 denseJoint).Holds (fun i=>point111.getD i false)∧
      ¬Covered 3 denseJoint [0,1] (readPoint point111) := by
  have fit := missing_point_sound 3 denseJoint [0,1] zero3 moves3 point111 (by
    intro i im
    simp at im
    omega) nonredundant_pair_missing
  refine ⟨(dense_chart_exact _).mpr ?_,fit.2⟩
  simpa [point111] using fit.1

theorem orbit_count_aux (n : Nat) (moves ps : Points) :
    (moves.foldl (expand n) ps).length=ps.length*2^moves.length := by
  induction moves generalizing ps with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons,ih,expand,List.length_append,List.length_map,List.length_cons,pow_succ]
    ring

theorem orbit_count (n : Nat) (base : Point) (moves : Points) :
    (orbit n base moves).length=2^moves.length := by
  simp [orbit,orbit_count_aux]

def unitMoves (n : Nat) : Points :=
  (List.range n).map fun i=>(List.range n).map fun j=>i==j

theorem cube_compressed :
    (build 6 6 (List.replicate 6 false) (unitMoves 6)).length=7 := by decide +kernel

theorem cube_actual_count :
    (orbit 6 (List.replicate 6 false) (unitMoves 6)).length=64 := by
  rw [orbit_count]
  rfl

def evenBasis : Points := [zero3,[true,true,false],[true,false,true],[false,true,true]]

theorem rational_only_membership : rationalCheck evenBasis.length (spanRows 3 evenBasis [true,false,false])=true := by decide +kernel

theorem even_modular_blocks : solve evenBasis.length 2 (spanRows 3 evenBasis [true,false,false])=false := by decide +kernel

def rankTwo : Points := [zero3,[true,true,false],[true,false,true]]

theorem modular_only_membership : solve rankTwo.length 2 (spanRows 3 rankTwo [false,true,true])=true := by decide +kernel

theorem rational_blocks : rationalCheck rankTwo.length (spanRows 3 rankTwo [false,true,true])=false := by decide +kernel

#print axioms dense_chart_points
#print axioms dense_board_shape
#print axioms dense_chart_exact
#print axioms redundant_pair_covered
#print axioms redundant_pair_relative_exact
#print axioms nonredundant_pair_missing
#print axioms nonredundant_witness
#print axioms orbit_count
#print axioms cube_compressed
#print axioms cube_actual_count
#print axioms rational_only_membership
#print axioms even_modular_blocks
#print axioms modular_only_membership
#print axioms rational_blocks

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

