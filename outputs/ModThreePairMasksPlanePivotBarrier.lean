import ModThreePairMasksPlanePivot

/-! A projected relation can require more than a conjunction of affine
inequalities even when arbitrary normals on the retained bits are allowed. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.PlanePivot.Barrier

set_option maxHeartbeats 1600000
set_option maxRecDepth 17000

abbrev Triple := Bool × Bool × Bool

def cross : List Rule := [((1,0),0),((0,1),0)]

def boundary (x : Triple) (last : Bool) : Point :=
  (bit x.1 + bit x.2.1,bit x.2.2 + bit last)

def word (x : Triple) (last : Bool) : List F :=
  [bit x.1,bit x.2.1,bit x.2.2,bit last]

theorem two_holes : ∀ p : Point,admitted cross p = false ↔ p = (0,2) ∨ p = (2,0) := by
  decide +kernel

theorem no_readout_representation :
    ¬ ∃ ls : List Rule,∀ p,(∀ l ∈ ls,reading l p ≠ l.2) ↔
      ∃ b,∀ r ∈ cross,reading r p + bit b ≠ r.2 := by
  intro h
  have miss : project cross = none := by decide +kernel
  have impossible := (project_available cross).mpr h
  simp [miss] at impossible

private def corner : Triple := (false,false,true)

private theorem admitted_slice : ∀ x : Triple,x ≠ corner → admitted cross (boundary x true) = true := by
  decide +kernel

private theorem other_same_value : ∀ a b c : F,∃ x : Triple,x ≠ corner ∧
    a*bit x.1 + b*bit x.2.1 + c*bit x.2.2 = c := by
  decide +kernel

private theorem four_coefficients {cs : List F} (h : cs.length = 4) :
    ∃ a b c d : F,cs = [a,b,c,d] := by
  rcases cs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp_all

theorem no_boundary_representation :
    ¬ ∃ out : System,Width 4 out ∧ ∀ (x : Triple) (last : Bool),
      (∀ r ∈ out,value r (word x last) ≠ 2) ↔ admitted cross (boundary x last) = true := by
  rintro ⟨out,size,exactOnCube⟩
  have miss : admitted cross (boundary corner true) = false := by decide +kernel
  have refused : ¬ ∀ r ∈ out,value r (word corner true) ≠ 2 := by
    rw [exactOnCube,miss]
    decide
  push Not at refused
  obtain ⟨r,used,bad⟩ := refused
  obtain ⟨a,b,c,d,coeffs⟩ := four_coefficients (size r used)
  obtain ⟨x,distinct,same⟩ := other_same_value a b c
  have other : value r (word x true) = value r (word corner true) := by
    simp only [word,value,coeffs,dot,corner]
    have z : bit false = 0 := rfl
    have o : bit true = 1 := rfl
    simp only [z,o,mul_zero,mul_one,zero_add,add_zero]
    linear_combination same
  exact ((exactOnCube x true).mpr (admitted_slice x distinct) r used) (other.trans bad)

end CanonicalResidual.ModThreeDense.PairMasks.PlanePivot.Barrier
