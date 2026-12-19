import ResidualColourNeighbourhoodBoundaryNAEAffineGuideCoupledComponentsNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.CoupledComponents

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open PhaseJoin.AffineClauseLearning (pin)

set_option maxRecDepth 28500
set_option maxHeartbeats 45000000

private def east : Row := [(2,true),(3,true),(4,true)]
private def west : Row := [(6,true),(7,true),(8,true)]
private def free : Row := [(10,true),(11,true),(12,true)]
private def core : Formula := [east,west,free]
private def tied : Formula := [east,west,free,[(2,true),(6,false)]]
private def closed : Board := Propagation.close (Propagation.init tied)

private theorem residual_rows : closed.2 = core := by decide +kernel

theorem partial_coupling_control :
    (ResidualProduct.groups closed.2).length = 3 ∧
    (components (visibleBoard closed)).length = 2 ∧
    (let sizes := (bundle (visibleBoard closed)).map (fun b => b.2.length)
     sizes.count 1 = 1 ∧ sizes.count 2 = 1) ∧
    ResidualProduct.independent closed = false ∧
    ResidualProduct.certified 1 closed = false ∧
    RankSearch.check 1 closed = false ∧
    preprocess 1 tied = true ∧ solve 1 tied = some true := by
  have pass : preprocess 1 tied = true := by decide +kernel
  exact ⟨by rw [residual_rows]; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,pass,by simp [solve,pass]⟩

private def redundant : Board :=
    (⟨[2,3,4,6,7,8],false⟩ :: chart [east,west],[east,west])

theorem redundant_support_control :
    (ResidualProduct.groups redundant.2).length = 2 ∧
    (components (visibleBoard redundant)).length = 1 ∧
    ((bundle (visibleBoard redundant)).all (fun b => ResidualProduct.certified 1 b)) = true ∧
    certified 1 redundant = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private def impossible : Board :=
    ([⟨[2,3],false⟩,pin (4,false),⟨[6,7],false⟩,pin (8,false),⟨[2,6],true⟩] ++
      chart [east,west],[east,west])

theorem incompatible_coupling_control :
    XORSAT.solve (visibleBoard impossible).1 = true ∧
    ((ResidualProduct.groups impossible.2).all (fun h =>
      RankSearch.check 1 (ResidualProduct.localBoard impossible h))) = true ∧
    (components (visibleBoard impossible)).length = 1 ∧
    certified 1 impossible = false ∧ ¬ BoardSat impossible := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have empty : XORSAT.solve (Propagation.close impossible).1 = false := by decide +kernel
  rintro ⟨a,model⟩
  have kept := (Propagation.close_exact impossible a).mpr model
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,kept.1⟩
  rw [empty] at yes
  contradiction

#eval ((ResidualProduct.groups closed.2).length,(components (visibleBoard closed)).length,
  ((bundle (visibleBoard closed)).map (fun b => b.2.length)).mergeSort,
  ResidualProduct.certified 1 closed,RankSearch.check 1 closed,ResidualProduct.solve 1 tied,solve 1 tied,
  certified 1 redundant,certified 1 impossible)

#print axioms partial_coupling_control
#print axioms redundant_support_control
#print axioms incompatible_coupling_control

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.CoupledComponents
