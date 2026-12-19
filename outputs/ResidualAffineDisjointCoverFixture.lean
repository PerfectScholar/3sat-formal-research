import ResidualAffineHornCovered
import ResidualAffineClauseLearningFixture

namespace CanonicalResidual.PhaseJoin.AffineClauseVolume.Fixture

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseLearning.Fixture (limit parity onlyZero)

def seven : Query := (parity,onlyZero)

def eight : Query := (parity,[(0,true),(1,true),(3,true)] :: onlyZero)

theorem seven_weight : partitioned seven = true ∧ totalWeight seven = 7 := by decide +kernel

theorem eight_weight : partitioned eight = true ∧ totalWeight eight = 8 := by decide +kernel

theorem decides_prior_fixed_point : Cofactor.AffineHorn.evaluateCovered (limit,[]) = some true := by decide +kernel

theorem rejects_complete_cover : solve eight = some false := by decide +kernel

def duplicate : Query := ([],[[(0,true)],[(0,true)]])

theorem overlap_guard : partitioned duplicate = false ∧ totalWeight duplicate = 8 ∧ solve duplicate = none := by
  decide +kernel

theorem repeated_denial_has_model : Satisfiable duplicate :=
  ⟨fun _ => true,by simp [duplicate,AffineSystem.Holds],by decide +kernel⟩

theorem correlated_literals : weight 3 [⟨[0,1],false⟩] [(0,true),(1,true)] = 4 := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineClauseVolume.Fixture

#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.Fixture.decides_prior_fixed_point
#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.Fixture.rejects_complete_cover
#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.Fixture.overlap_guard
