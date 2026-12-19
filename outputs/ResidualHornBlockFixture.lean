import ResidualHornBlockEmbeddingNative
import ResidualPhaseAffineViews

namespace CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Fixture

open Cslib.Logic.PL

def cycle : Query :=
  ([[(2,false),(3,false),(0,true)],[(0,false),(2,true)],[(0,false),(3,true)],
    [(0,false),(1,true)],[(1,false),(0,true)],[(1,false),(4,true),(5,true)]],[0,1])

theorem cycle_ready : ready cycle = true := by decide +kernel

theorem cycle_not_affine : Neighbourhood.AffineViews.transform (Neighbourhood.MixedAffine.fromCNF cycle.1,cycle.2) = none := by
  decide +kernel

theorem cycle_not_global_horn : hornCheck cycle.1 = false := by decide +kernel

def sample (x y z w : Bool) : List Nat :=
  (if x then [2] else []) ++ (if y then [3] else []) ++ (if z then [4] else []) ++ (if w then [5] else [])

theorem cycle_projects (x y z w : Bool) : evaluate (cycle,sample x y z w) = some (!(x && y) || (z || w)) := by
  cases x <;> cases y <;> cases z <;> cases w <;> decide +kernel

theorem cycle_uses_shared_witness : (witnessSample (cycle,[2,3,5])).contains 0 = true ∧
    (witnessSample (cycle,[2,3,5])).contains 1 = true := by decide +kernel

def conditional : Query := ([[(2,true),(0,true),(1,true)]],[0,1])

theorem dynamic_acceptance : ready conditional = false ∧
    evaluate (conditional,[2]) = some true ∧ evaluate (conditional,[]) = none := by decide +kernel

def implication : Query := ([[(0,false),(1,true)]],[0,1])

theorem attaching_positive_can_fail :
    CNF.eval (TernaryTable.assignment (witnessSample (implication,[]))) [[(0,true)]] = false ∧
    evaluate ((implication.1 ++ [[(0,true)]],implication.2),[]) = some true := by decide +kernel

end CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Fixture

#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Fixture.cycle_projects
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Fixture.dynamic_acceptance
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Fixture.attaching_positive_can_fail
