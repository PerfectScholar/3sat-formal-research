import ResidualMonotoneSelectorAffineClausePeelNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin

set_option maxRecDepth 8800
set_option maxHeartbeats 2400000

def pair : CNF Nat := [[(11,true),(10,true),(13,true)],[(11,false),(12,true),(14,true)]]

def endRow : Clause Nat := [(13,false)]

def phaseCore (phase : Bool) : Closed := ([⟨[13,14],phase⟩],pair ++ [endRow])

def phasePlan : Plan :=
  ([],([((0,1),[(10,false)]),((2,3),[(12,false)]),((4,5),[(11,false)])],[[(0,1),(2,3)]]))

def observedPivot : Plan := ([],phasePlan.2.1,[[(0,1),(2,3),(4,5)]])

theorem parity_enforces_resolvent :
    CoveredPivot.safe (phaseCore true).2 11 = false ∧
      safe (phaseCore true).1 ((phaseCore true).2,11) = true ∧
      (prepare phasePlan (phaseCore true)) = ([],[endRow]) ∧
      (reachable (observe phasePlan (phaseCore true)) (deltaSeeds phasePlan)).contains 13 = true ∧
      reachable (prepare phasePlan (phaseCore true)) (deltaSeeds phasePlan) = [10,12] := by
  decide +kernel

theorem reversing_parity_retains_resolvent :
    safe (phaseCore false).1 ((phaseCore false).2,11) = false ∧
      (prepare phasePlan (phaseCore false)).2 = (phaseCore false).2 ∧
      (reachable (prepare phasePlan (phaseCore false)) (deltaSeeds phasePlan)).contains 13 = true := by
  decide +kernel

theorem a_used_delta_protects_its_pivot :
    eligible ((phaseCore true).1,deltaSeeds observedPivot) ((phaseCore true).2,11) = false ∧
      (prepare observedPivot (phaseCore true)).2 = (phaseCore true).2 := by
  decide +kernel

theorem opposite_phase_replies :
    solveClosed phasePlan (phaseCore true) = some true ∧
      solveClosed phasePlan (phaseCore false) = some false ∧
      solveClosed observedPivot (phaseCore true) = some false ∧
      solveClosed phasePlan ((phaseCore false).1,[endRow]) = some true := by
  decide +kernel

private def twoJointRows : CNF Nat := [[(13,true),(15,true)],[(13,true),(15,false)]]

def jointContext : Closed := ((phaseCore false).1,pair ++ twoJointRows)

theorem joint_clauses_missed :
    safe jointContext.1 (jointContext.2,11) = false ∧
      (BoundedPivot.outsideRows (jointContext.2,11)) = twoJointRows := by
  decide +kernel

theorem joint_clauses_do_suffice (a : Nat → Bool) (fit : twoJointRows.eval a = true) :
    ∃ b : Bool, jointContext.2.eval (Function.update a 11 b) = true := by
  have unit : a 13 = true := by
    cases hit : a 13 <;> cases bit : a 15 <;>
      simp_all [twoJointRows,CNF.eval,Clause.eval,Literal.eval]
  refine ⟨false,?_⟩
  have unchanged : twoJointRows.eval (Function.update a 11 false) = true := by
    rw [CNF.eval_congr (τ := a) (fun v used => ?_)]
    · exact fit
    · apply Function.update_of_ne
      intro eq
      subst v
      exact (show 11 ∉ twoJointRows.vars by decide) used
  rw [jointContext,CNF.eval_append,Bool.and_eq_true]
  refine ⟨?_,unchanged⟩
  simp [pair,CNF.eval,Clause.eval,Literal.eval,unit]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

