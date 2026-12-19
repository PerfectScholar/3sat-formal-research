import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPins

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

open Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 3000000

def Scoped (n : Nat) (is : List Nat) : Prop := ∀ i∈is,i<n

def validPins (n : Nat) (is : List Nat) : Bool := is.all (fun i=>decide (i<n))

theorem valid_pins_exact (n : Nat) (is : List Nat) :
    validPins n is=true↔Scoped n is := by
  simp [validPins,Scoped,List.all_eq_true]

def homogeneous (rs : Rows) : Rows := rs.map (fun r=>(r.1,0))

theorem homogeneous_exact (n : Nat) (rs : Rows) (z : Nat→Int) :
    Solution n (homogeneous rs) z↔HomogeneousSolution n rs z := by
  constructor
  · intro h r rm
    exact h _ (List.mem_map_of_mem rm)
  · intro h r rm
    obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
    exact h old om

def pinSystem (n : Nat) (rs : Rows) (is : List Nat) (target : Nat→Int) : Rows :=
  (is.map fun i=>coordinateRow n i (target i))++rs

theorem pin_system_exact (n : Nat) (rs : Rows) (is : List Nat) (target : Nat→Int) (z : Nat→Int)
    (scope : Scoped n is) :
    Solution n (pinSystem n rs is target) z↔Solution n rs z∧Pins is target z := by
  constructor
  · intro fit
    refine ⟨fun r rm=>fit r (List.mem_append_right _ rm),fun i im=>?_⟩
    have h := fit _ (List.mem_append_left _ (List.mem_map_of_mem im))
    change value n (coordinateRow n i (target i)) z=target i at h
    rw [coordinate_value n i (target i) z (scope i im)] at h
    exact h
  · rintro ⟨fit,pins⟩ r rm
    rcases List.mem_append.mp rm with pr|rr
    · obtain ⟨i,im,rfl⟩ := List.mem_map.mp pr
      change value n (coordinateRow n i (target i)) z=target i
      rw [coordinate_value n i (target i) z (scope i im)]
      exact pins i im
    · exact fit r rr

theorem pinned_solve_exact (n : Nat) (rs : Rows) (is : List Nat) (target : Nat→Int) (scope : Scoped n is) :
    integerSolve n (pinSystem n rs is target)=true↔Covered n rs is target := by
  rw [integer_solve_exact]
  exact exists_congr (fun z=>pin_system_exact n rs is target z scope)

theorem kernel_unit_exact (n : Nat) (rs : Rows) (is : List Nat) (i : Nat) (scope : Scoped n is) :
    integerSolve n (pinSystem n (homogeneous rs) is (oneAt i))=true↔
      ∃ z,HomogeneousSolution n rs z∧Pins is (oneAt i) z := by
  rw [pinned_solve_exact _ _ _ _ scope]
  unfold Covered
  simp only [homogeneous_exact]

theorem pin_columns_same (n : Nat) (rs : Rows) (is : List Nat) (u v : Nat→Int) :
    columns n (pinSystem n rs is u)=columns n (pinSystem n rs is v) := by
  unfold columns pinSystem
  simp only [List.map_append,List.map_map,Function.comp_def,coeff,coordinateRow]

theorem pin_divisor_independent (n : Nat) (rs : Rows) (is : List Nat) (u v : Nat→Int) :
    divisor n (pinSystem n rs is u)=divisor n (pinSystem n rs is v) := by
  unfold divisor
  rw [pin_columns_same n rs is u v]
  simp [pinSystem]

def sharedDivisor (n : Nat) (rs : Rows) (is : List Nat) : Int :=
  divisor n (pinSystem n (homogeneous rs) is (fun _=>0))

def unitQuery (n : Nat) (rs : Rows) (is : List Nat) (d : Int) (i : Nat) : Bool :=
  withDivisor n d (pinSystem n (homogeneous rs) is (oneAt i))

theorem shared_query_exact (n : Nat) (rs : Rows) (is : List Nat) (i : Nat) (scope : Scoped n is) :
    unitQuery n rs is (sharedDivisor n rs is) i=true↔
      ∃ z,HomogeneousSolution n rs z∧Pins is (oneAt i) z := by
  rw [←kernel_unit_exact n rs is i scope]
  unfold unitQuery sharedDivisor withDivisor
  rw [integer_solve_body, pin_divisor_independent n (homogeneous rs) is (fun _=>0) (oneAt i)]

def directionTest (n : Nat) (rs : Rows) (is : List Nat) : Bool :=
  let d := sharedDivisor n rs is
  validPins n is && is.all (unitQuery n rs is d)

theorem direction_test_exact (n : Nat) (rs : Rows) (is : List Nat) :
    directionTest n rs is=true↔Scoped n is∧Directions n rs is := by
  unfold directionTest
  rw [Bool.and_eq_true,valid_pins_exact,List.all_eq_true]
  constructor
  · rintro ⟨scope,h⟩
    exact ⟨scope,fun i im=>(shared_query_exact _ _ _ _ scope).mp (h i im)⟩
  · rintro ⟨scope,h⟩
    exact ⟨scope,fun i im=>(shared_query_exact _ _ _ _ scope).mpr (h i im)⟩

def cubeTest (n : Nat) (rs : Rows) (is : List Nat) : Bool :=
  integerSolve n rs && directionTest n rs is

theorem cube_test_exact (n : Nat) (rs : Rows) (is : List Nat) :
    cubeTest n rs is=true↔Scoped n is∧BooleanCoverage n rs is := by
  rw [cubeTest,Bool.and_eq_true,integer_solve_exact,direction_test_exact,cube_coverage_exact]
  tauto

theorem direction_test_mono (n : Nat) (rs : Rows) (is js : List Nat) (sub : js⊆is)
    (yes : directionTest n rs is=true) : directionTest n rs js=true := by
  obtain ⟨scope,dir⟩ := (direction_test_exact n rs is).mp yes
  exact (direction_test_exact n rs js).mpr ⟨fun i im=>scope i (sub im),directions_mono _ _ _ _ sub dir⟩

theorem direction_empty (n : Nat) (rs : Rows) : directionTest n rs []=true := by
  simp [directionTest,validPins]

#print axioms homogeneous_exact
#print axioms pin_system_exact
#print axioms pinned_solve_exact
#print axioms kernel_unit_exact
#print axioms pin_columns_same
#print axioms pin_divisor_independent
#print axioms shared_query_exact
#print axioms direction_test_exact
#print axioms cube_test_exact
#print axioms direction_test_mono
#print axioms direction_empty

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

