import ResidualAffinePhaseMaskGramAlternationOrderBarrier
import ResidualAffinePhaseMaskGramAlternationRunControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Closure.Controls

open Cslib.Logic.PL Cslib.Complexity
open StreamControls (pinFirst pinLast pin_first_prefixes)
open Difference.Controls (weightOne)
open OrderBarrier (triangle)

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem pin_orders_same_step : RankOneClosure.step pinFirst = RankOneClosure.step pinLast := by
  decide +kernel

theorem pin_orders_same_closure : RankOneClosure.close pinFirst = RankOneClosure.close pinLast := by
  have firstLength : pinFirst.2.length = 4 := rfl
  have lastLength : pinLast.2.length = 4 := rfl
  unfold RankOneClosure.close
  rw [firstLength,lastLength]
  change (RankOneClosure.step^[3]) (RankOneClosure.step pinFirst) =
    (RankOneClosure.step^[3]) (RankOneClosure.step pinLast)
  rw [pin_orders_same_step]

theorem pin_last_after_closure : ∃ b, Closure.decide pinLast = some b := by
  apply (Closure.decide_iff pinLast).mpr
  rw [← pin_orders_same_closure]
  exact close_inherits pin_first_prefixes

def aliasPin : Query := ([⟨[2,3],false⟩],weightOne ++ [[(2,false),(3,false)]])

theorem alias_pin_promoted : ∃ e, RankOneClosure.inspect (aliasPin.1,[(2,false),(3,false)]) = some e := by
  have h := RankOneClosure.inspect_complete (F := aliasPin.1)
    (c := [(2,false),(3,false)]) (show RankOneClosure.Local aliasPin.1 [(2,false),(3,false)] from by
      refine ⟨⟨[2],false⟩,fun a on => ?_⟩
      have pair : a 2 + a 3 = false := by
        simpa [AffineEquation.Holds] using on ⟨[2,3],false⟩ List.mem_cons_self
      cases x : a 2 <;> cases y : a 3 <;>
        simp_all [AffineEquation.Holds,Clause.eval_cons,Clause.eval_nil,Literal.eval])
  exact Option.isSome_iff_exists.mp h

#guard (decideQuery pinLast).isNone
#guard Closure.decide pinLast == some true
#guard (decideQuery aliasPin).isNone
#guard Closure.decide aliasPin == some true
#guard (Closure.decide (MinimumClause.ofCNF triangle)).isNone
#guard Closure.solveCNF triangle == some true

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Closure.Controls
