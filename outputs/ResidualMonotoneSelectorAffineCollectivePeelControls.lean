import ResidualMonotoneSelectorAffineCollectivePeelSolve
import ResidualMonotoneSelectorAffineCollectivePeelDepth
import ResidualMonotoneSelectorAffineClausePeelControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin

set_option maxRecDepth 8800
set_option maxHeartbeats 2400000

theorem joint_control_is_removed :
    safe jointContext.1 (jointContext.2,11) = false ∧
      factored jointContext.1 (jointContext.2,11) = true ∧
      (prepare phasePlan jointContext).2.length = 2 ∧
      reachable (prepare phasePlan jointContext) (deltaSeeds phasePlan) = [10,12] ∧
      solveClosed phasePlan jointContext = some true := by
  decide +kernel

theorem even_phase_still_needs_pivot :
    criterion (phaseCore false).1 ((phaseCore false).2,11) = false ∧
      solveClosed phasePlan (phaseCore false) = some false ∧
      solveClosed observedPivot (phaseCore true) = some false := by
  decide +kernel

def pivotRows (n : Nat) : CNF Nat := [[(0,true),(n+1,true)],[(0,false),(n+1,true)]]

def fullChain (n : Nat) : CNF Nat := pivotRows n ++ chain n

def splitChain (n i : Nat) : CNF Nat := pivotRows n ++ ((chain n).filter (· != chainRow i))

def endPlan (n : Nat) : Plan := ([],([((0,1),[(n+1,false)])],[[(0,1)]]))

theorem single_missing_link_reverses_cover :
    factored [] (fullChain 4,0) = true ∧ factored [] (splitChain 4 3,0) = false ∧
      safe [] (fullChain 4,0) = false ∧
      solveClosed (endPlan 4) ([],splitChain 4 3) = some false ∧
      solveClosed (endPlan 4) ([],BoundedPivot.outsideRows (splitChain 4 3,0)) = some true := by
  decide +kernel

private def repeated : CNF Nat := [[(0,true),(1,true)],[(0,true),(1,true)],
  [(0,false),(1,true)],[(0,false),(2,true)],[(1,true)]]

theorem repeats_share_one_conditioned_side :
    (sides (repeated,0)).1 = [[(1,true)]] ∧
      (sides (repeated,0)).2.length = 2 ∧ factored [] (repeated,0) = true := by
  decide +kernel

def noUnitExterior : CNF Nat := [[(1,true),(2,false),(3,false)],[(1,true),(2,false),(3,true)],
  [(1,true),(2,true),(3,false)],[(1,true),(2,true),(3,true)]]

theorem stalled_after_both_denials :
    (conditioned ([],noUnitExterior) (endpoint 0)).2 = noUnitExterior ∧
      factored [] (pivotRows 0 ++ noUnitExterior,0) = false ∧
      safe [] (pivotRows 0 ++ noUnitExterior,0) = false := by
  decide +kernel

theorem stalled_exterior_still_implies_endpoint (a : Nat → Bool) (ok : noUnitExterior.eval a = true) :
    (endpoint 0).eval a = true := by
  cases b1 : a 1 <;> cases b2 : a 2 <;> cases b3 : a 3 <;>
    simp_all [noUnitExterior,endpoint,CNF.eval,Clause.eval,Literal.eval]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

