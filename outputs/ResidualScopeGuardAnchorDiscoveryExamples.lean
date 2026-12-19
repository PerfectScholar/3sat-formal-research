import ResidualScopeGuardAnchorOrder
import ResidualScopeGuardAnchorChoice
import ResidualScopeGuardAnchorChainExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorOrder.Examples

open Cslib.Logic.PL Cslib.Complexity
open GuardAnchorChain.Examples (anchors linked motifs)

theorem recovers_reversed_relay :
    order (GuardFactor.frame (linked true true),anchors) = anchors.reverse ∧
      solve (linked true true,anchors) = some true ∧ solve (linked false true,anchors.reverse) = some false := by
  decide +kernel

def tied : CNF Nat := [[(1,false),(3,true)],[(3,false),(1,true)]]

theorem ties_retain_input_order :
    order (tied,anchors) = anchors ∧ order (tied,anchors.reverse) = anchors.reverse := by
  decide +kernel

def unlinked : CNF Nat := GuardAnchorChain.network [[(4,false)],[(5,true)]] motifs

theorem incomparable_pool_declines :
    GuardAnchorChain.covers (unlinked,anchors) = true ∧ solve (unlinked,anchors) = none := by
  decide +kernel

theorem satisfiable_without_any_cover :
    (GuardAnchorChoice.reduce [[]]).Satisfiable ∧ GuardAnchorChoice.reduce [[]] ∉ GuardAnchorChoice.Language := by
  refine ⟨GuardAnchorChoice.reduce_satisfiable _,fun yes => ?_⟩
  have valid := ((GuardAnchorChoice.reduce_exact _).mp yes).1 [] (by simp)
  have empty := valid.1
  simp at empty

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorOrder.Examples
