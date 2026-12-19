import ResidualComponentCutLocalClosureFixed
import ResidualScopeGuardResolutionChainsExamples
import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCutsExamples

namespace CanonicalResidual.ComponentCutLocalClosure.Examples

open Cslib.Logic.PL
open PinSummary.ExteriorScope

private def shared : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,true),(2,true)]]

private def impossible : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(1,true)],[(0,false),(1,false)]]

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem shared_row_then_pivot :
    [(1,true),(2,true)] ∈ learned shared ∧
      step (start shared) = (false,[[(1,true),(2,true)]]) ∧
      prepare shared = [] ∧ run 0 shared = some true := by
  decide +kernel

theorem incompatible_binary_control : run 0 impossible = some false := by
  decide +kernel

theorem fano_unchanged_and_undecided :
    prepare NAE.fano = NAE.fano ∧ run 1 NAE.fano = none := by
  have close := GuardResolutionChains.Examples.fano_stalls.1
  have same : learned NAE.fano = NAE.fano := by
    unfold learned GuardResolutionChains.strengthen
    rw [close,List.filter_nil,List.append_nil]
    decide +kernel
  have before : start NAE.fano = (false,NAE.fano) := by decide +kernel
  have noPivot : BoundedPivot.pick (learned (start NAE.fano).2) = none := by
    rw [before,same]
    decide +kernel
  have stop : step (start NAE.fano) = (true,NAE.fano) := by
    rw [step_none (by simp [before]) noPivot,before,same]
  have result : prepare NAE.fano = NAE.fano := by
    unfold prepare prepareState
    rw [Function.iterate_succ_apply,stop,Function.iterate_fixed (step_stopped rfl)]
  refine ⟨result,?_⟩
  simpa [run,result] using GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Examples.fano_undecided_at_one.1

end CanonicalResidual.ComponentCutLocalClosure.Examples
