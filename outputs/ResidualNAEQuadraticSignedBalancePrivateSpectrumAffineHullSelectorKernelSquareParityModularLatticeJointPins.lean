import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeParityImageBank
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeParityImageControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 3000000

def oneAt (i j : Nat) : Int := if j=i then 1 else 0

def Solution (n : Nat) (rs : Rows) (z : Nat→Int) : Prop :=
  ∀ r∈rs,value n r z=r.2

def HomogeneousSolution (n : Nat) (rs : Rows) (z : Nat→Int) : Prop :=
  ∀ r∈rs,value n r z=0

def Pins (is : List Nat) (target z : Nat→Int) : Prop :=
  ∀ i∈is,z i=target i

def Covered (n : Nat) (rs : Rows) (is : List Nat) (target : Nat→Int) : Prop :=
  ∃ z,Solution n rs z∧Pins is target z

def FullCoverage (n : Nat) (rs : Rows) (is : List Nat) : Prop :=
  ∀ target : Nat→Int,Covered n rs is target

def BooleanCoverage (n : Nat) (rs : Rows) (is : List Nat) : Prop :=
  ∀ a : Nat→Bool,Covered n rs is (fun i=>PrimitiveModFour.truth (a i))

def BasisCoverage (n : Nat) (rs : Rows) (is : List Nat) : Prop :=
  Covered n rs is (fun _=>0)∧∀ i∈is,Covered n rs is (oneAt i)

def Directions (n : Nat) (rs : Rows) (is : List Nat) : Prop :=
  ∀ i∈is,∃ v,HomogeneousSolution n rs v∧Pins is (oneAt i) v

theorem difference_value (n : Nat) (r : Row) (x y : Nat→Int) :
    value n r (fun j=>x j-y j)=value n r x-value n r y := by
  unfold value
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem basis_has_directions (n : Nat) (rs : Rows) (is : List Nat) (cover : BasisCoverage n rs is) :
    Directions n rs is := by
  obtain ⟨⟨x,xfit,xpins⟩,units⟩ := cover
  intro i im
  obtain ⟨y,yfit,ypins⟩ := units i im
  refine ⟨fun j=>y j-x j,fun r rm=>?_,fun j jm=>?_⟩
  · rw [difference_value,yfit r rm,xfit r rm,sub_self]
  · change y j-x j=oneAt i j
    rw [ypins j jm,xpins j jm,sub_zero]

theorem sum_adjust_value (n : Nat) (r : Row) (s : Finset Nat) (c z : Nat→Int) (v : Nat→Nat→Int) :
    value n r (fun j=>z j+∑ i∈s,c i*v i j)=
      value n r z+∑ i∈s,c i*value n r (v i) := by
  unfold value
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem adjust_joint (n : Nat) (rs : Rows) (is : List Nat) (directions : Directions n rs is)
    (z target : Nat→Int) (fit : Solution n rs z) (k : Int)
    (compat : ∀ i∈is,Int.ModEq k (z i) (target i)) :
    ∃ w,Solution n rs w∧Pins is target w∧∀ j,Int.ModEq k (w j) (z j) := by
  classical
  let v : Nat→Nat→Int := fun i=>if h : i∈is then Classical.choose (directions i h) else fun _=>0
  have vk (i : Nat) (im : i∈is) : HomogeneousSolution n rs (v i) := by
    simpa only [v,dite_eq_left im] using (Classical.choose_spec (directions i im)).1
  have vp (i j : Nat) (im : i∈is) (jm : j∈is) : v i j=oneAt i j := by
    simpa only [v,dite_eq_left im] using (Classical.choose_spec (directions i im)).2 j jm
  let s := is.toFinset
  let c := fun i=>target i-z i
  let w := fun j=>z j+∑ i∈s,c i*v i j
  refine ⟨w,fun r rm=>?_,fun j jm=>?_,fun j=>?_⟩
  · change value n r (fun j=>z j+∑ i∈s,c i*v i j)=r.2
    rw [sum_adjust_value,fit r rm]
    have h : (∑ i∈s,c i*value n r (v i))=0 := by
      apply Finset.sum_eq_zero
      intro i im
      have held : i∈is := List.mem_toFinset.mp im
      rw [vk i held r rm,mul_zero]
    rw [h,add_zero]
  · change z j+(∑ i∈s,c i*v i j)=target j
    have mem : j∈s := List.mem_toFinset.mpr jm
    rw [Finset.sum_eq_single j]
    · rw [vp j j jm jm]
      simp [oneAt,c]
    · intro i im neq
      rw [vp i j (List.mem_toFinset.mp im) jm]
      have ne : j≠i := Ne.symm neq
      simp [oneAt,ne]
    · exact fun h=>False.elim (h mem)
  · apply Int.modEq_iff_dvd.mpr
    have dvd : k∣∑ i∈s,c i*v i j := by
      apply Finset.dvd_sum
      intro i im
      exact (Int.modEq_iff_dvd.mp (compat i (List.mem_toFinset.mp im))).mul_right _
    change k∣z j-(z j+∑ i∈s,c i*v i j)
    rw [show z j-(z j+∑ i∈s,c i*v i j)=-(∑ i∈s,c i*v i j) by ring]
    exact dvd_neg.mpr dvd

theorem directions_cover (n : Nat) (rs : Rows) (is : List Nat)
    (initial : IntegralFeasible n rs) (directions : Directions n rs is) : FullCoverage n rs is := by
  obtain ⟨z,fit⟩ := initial
  intro target
  obtain ⟨w,wfit,wpins,_⟩ := adjust_joint n rs is directions z target fit 1 (fun i _=>by simp [Int.ModEq])
  exact ⟨w,wfit,wpins⟩

theorem boolean_basis (n : Nat) (rs : Rows) (is : List Nat) :
    BooleanCoverage n rs is↔BasisCoverage n rs is := by
  constructor
  · intro h
    refine ⟨?_,fun i im=>?_⟩
    · simpa [PrimitiveModFour.truth] using h (fun _=>false)
    · have t : (fun j=>PrimitiveModFour.truth (j==i))=oneAt i := by
        funext j
        simp [PrimitiveModFour.truth,oneAt]
      rw [←t]
      exact h (fun j=>j==i)
  · intro h
    have initial : IntegralFeasible n rs := by
      obtain ⟨z,fit,_⟩ := h.1
      exact ⟨z,fit⟩
    intro a
    exact directions_cover n rs is initial (basis_has_directions n rs is h) _

theorem full_coverage_exact (n : Nat) (rs : Rows) (is : List Nat) :
    FullCoverage n rs is↔IntegralFeasible n rs∧Directions n rs is := by
  constructor
  · intro h
    have b : BasisCoverage n rs is := ⟨h _,fun i _=>h (oneAt i)⟩
    obtain ⟨z,fit,_⟩ := b.1
    exact ⟨⟨z,fit⟩,basis_has_directions n rs is b⟩
  · rintro ⟨base,dir⟩
    exact directions_cover n rs is base dir

theorem cube_coverage_exact (n : Nat) (rs : Rows) (is : List Nat) :
    BooleanCoverage n rs is↔IntegralFeasible n rs∧Directions n rs is := by
  constructor
  · intro h
    have b := (boolean_basis n rs is).mp h
    obtain ⟨z,fit,_⟩ := b.1
    exact ⟨⟨z,fit⟩,basis_has_directions n rs is b⟩
  · rintro ⟨base,dir⟩ a
    exact directions_cover n rs is base dir _

theorem directions_mono (n : Nat) (rs : Rows) (is js : List Nat) (sub : js⊆is) :
    Directions n rs is→Directions n rs js := by
  intro h i im
  obtain ⟨v,fit,pins⟩ := h i (sub im)
  exact ⟨v,fit,fun j jm=>pins j (sub jm)⟩

theorem coverage_parity_adjust (n : Nat) (rs : Rows) (is : List Nat) (a : Nat→Bool)
    (base : liftParity n rs a) (covered : BooleanCoverage n rs is) :
    ∃ z,Dyadic.Matches z a∧Solution n rs z∧Pins is (fun i=>PrimitiveModFour.truth (a i)) z := by
  obtain ⟨z,matchZ,fit⟩ := base
  have d := ((cube_coverage_exact n rs is).mp covered).2
  obtain ⟨w,wfit,wpins,congr⟩ := adjust_joint n rs is d z (fun i=>PrimitiveModFour.truth (a i)) fit 2
    (fun i _=>matchZ i)
  exact ⟨w,fun j=>(congr j).trans (matchZ j),wfit,wpins⟩

#print axioms basis_has_directions
#print axioms sum_adjust_value
#print axioms adjust_joint
#print axioms directions_cover
#print axioms boolean_basis
#print axioms full_coverage_exact
#print axioms cube_coverage_exact
#print axioms directions_mono
#print axioms coverage_parity_adjust

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

