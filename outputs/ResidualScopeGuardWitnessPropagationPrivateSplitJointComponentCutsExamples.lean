import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCuts
import ResidualNAEClosureFixtures

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Examples

open Cslib.Logic.PL

private def opposite (names : List Nat) : CNF Nat :=
  [names.map fun v => (v,true), names.map fun v => (v,false)]

private def fan : CNF Nat := [[0,1,2],[0,2,3],[0,3,1]].flatMap opposite

private def shift (d : Nat) (f : CNF Nat) : CNF Nat :=
  f.map (fun r => r.map fun l => (l.1+d,l.2))

private def twoFans : CNF Nat := fan ++ shift 4 fan

private def joinedFans : CNF Nat := [(8,true),(1,true),(5,true)] :: twoFans

private def forcedEqual : CNF Nat :=
  [[0,3],[3,1],[1,4],[4,2],[0,1,2]].flatMap opposite

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem two_fans_undecided_without_factoring :
    localCheck (fun g => base g.unitPropagate) twoFans = none := by decide +kernel

theorem two_fans_undecided_without_pivots : solve 0 twoFans = none := by decide +kernel

theorem two_fans_accept : solve 1 twoFans = some true := by decide +kernel

theorem joined_fans_need_more_than_one_level :
    (GuardFactor.visibleBlocks joinedFans.unitPropagate).length = 1 ∧
      solve 1 joinedFans = none := by decide +kernel

theorem joined_fans_split_after_pin :
    (GuardFactor.visibleBlocks (joinedFans.restrict 8 true).unitPropagate).length = 2 ∧
      solve 1 (joinedFans.restrict 8 true) = some true := by decide +kernel

theorem joined_fans_accept : solve 2 joinedFans = some true := by decide +kernel

theorem forced_equal_undecided_without_pivots : solve 0 forcedEqual = none := by decide +kernel

theorem forced_equal_reject : solve 1 forcedEqual = some false := by decide +kernel

theorem disjoint_forced_equal_reject : solve 1 (twoFans ++ shift 8 forcedEqual) = some false := by
  decide +kernel

theorem fano_undecided_at_one : solve 1 NAE.fano = none ∧ ¬ NAE.fano.Satisfiable := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨a,model⟩
  have yes : (NAE.fano ++ ConsequenceClosure.atRound (ConsequenceClosure.prepare NAE.fano) 1).eval a = true :=
    (ConsequenceClosure.atRound_eval (ConsequenceClosure.prepare NAE.fano) 1 a).trans model
  have no := (CNF.eval_eq_true_iff ..).mp yes []
    (List.mem_append_right _ NAE.fano_affine_rejects_first)
  simp at no

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Examples
