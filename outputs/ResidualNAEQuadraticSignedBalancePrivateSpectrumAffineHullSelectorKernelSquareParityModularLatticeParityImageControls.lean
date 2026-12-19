import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeParityImageNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

def oddObstruction : Rows := [([6,9],2)]

theorem dyadic_board_alive : XORSAT.solve (Precision.completeBoard 2 oddObstruction)=true := by decide +kernel

theorem integer_board_dead : XORSAT.solve (integerBoard 2 oddObstruction)=false := by decide +kernel

theorem prior_gap_one_rejects : integerRejectsOne ProductFeedback.Controls.oddGap=true := by
  rw [integer_rejects_one_eq,prior_gap_automatic]

theorem prior_joint_one_survives : integerRejectsOne jointGap=false := by
  rw [integer_rejects_one_eq,joint_gap_survives]

def denseJoint : Rows := [([2,3,7],6)]

def evenPattern : Nat→Bool := fun _=>false

theorem joint_even_lift : liftParity 3 denseJoint evenPattern := by
  let z := fun i : Nat=>if i=1 then (2:Int) else 0
  refine ⟨z,fun i=>?_,fun r rm=>?_⟩
  · by_cases h : i=1 <;> simp [z,h,evenPattern,PrimitiveModFour.truth,Int.ModEq]
  · simp [denseJoint] at rm
    subst r
    norm_num [value,coeff,Finset.sum_range_succ,z]

theorem joint_even_board : (integerBoard 3 denseJoint).Holds evenPattern :=
  (integer_board_exact _ _ _).mpr joint_even_lift

theorem joint_single_pins (i : Nat) (hi : i<3) :
    integerProbe 3 denseJoint i 0=true∧integerProbe 3 denseJoint i 1=true := by
  interval_cases i <;> decide +kernel

theorem joint_single_even_lifts (i : Nat) (hi : i<3) :
    ∃ z : Nat→Int,Dyadic.Matches z evenPattern∧z i=0∧∀ r∈denseJoint,value 3 r z=r.2 :=
  exact_pin_adjust _ _ _ _ _ (joint_single_pins i hi).1 (joint_single_pins i hi).2 hi joint_even_lift Int.ModEq.rfl

def pairRows : Rows := coordinateRow 3 1 0::coordinateRow 3 2 0::denseJoint

theorem joint_pair_integer_live : integerSolve 3 pairRows=true := by decide +kernel

theorem joint_pair_even_dead : ¬(integerBoard 3 pairRows).Holds evenPattern := by
  intro h
  obtain ⟨z,matchZ,fit⟩ := (integer_board_exact _ _ _).mp h
  have a := fit (coordinateRow 3 1 0) (by simp [pairRows])
  have b := fit (coordinateRow 3 2 0) (by simp [pairRows])
  rw [coordinate_value 3 1 0 z (by decide)] at a
  rw [coordinate_value 3 2 0 z (by decide)] at b
  have az : z 1=0 := a
  have bz : z 2=0 := b
  have row := fit ([2,3,7],6) (by simp [pairRows,denseJoint])
  simp [value,coeff,Finset.sum_range_succ,az,bz] at row
  have h0 : Int.ModEq 2 (z 0) 0 := matchZ 0
  have dvd := Int.modEq_iff_dvd.mp h0
  omega

def asymmetric : Rows := [([1,-2],0)]

def yOdd : Nat→Bool := fun i=>i==1

theorem asymmetric_old_lift : liftParity 2 asymmetric yOdd := by
  let z := fun i : Nat=>if i=0 then (2:Int) else if i=1 then 1 else 0
  refine ⟨z,fun i=>?_,fun r rm=>?_⟩
  · by_cases h0 : i=0
    · subst i; decide
    · by_cases h1 : i=1 <;> simp [z,h0,h1,yOdd,PrimitiveModFour.truth,Int.ModEq]
  · simp [asymmetric] at rm
    subst r
    norm_num [value,coeff,Finset.sum_range_succ,z]

theorem asymmetric_pin_dead : ¬(integerBoard 2 (coordinateRow 2 0 0::asymmetric)).Holds yOdd := by
  intro h
  obtain ⟨z,matchZ,pin,fit⟩ := (pin_image_exact 2 asymmetric 0 0 yOdd (by decide)).mp h
  have row := fit ([1,-2],0) (by simp [asymmetric])
  simp [value,coeff,Finset.sum_range_succ,pin] at row
  have mod : Int.ModEq 2 (z 1) 1 := matchZ 1
  have dvd := Int.modEq_iff_dvd.mp mod
  omega

#print axioms dyadic_board_alive
#print axioms integer_board_dead
#print axioms prior_gap_one_rejects
#print axioms prior_joint_one_survives
#print axioms joint_even_lift
#print axioms joint_even_board
#print axioms joint_single_pins
#print axioms joint_single_even_lifts
#print axioms joint_pair_integer_live
#print axioms joint_pair_even_dead
#print axioms asymmetric_old_lift
#print axioms asymmetric_pin_dead

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

