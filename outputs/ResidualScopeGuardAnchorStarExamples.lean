import ResidualScopeGuardAnchorStarLower
import ResidualScopeGuardWitnessCoverExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorStar.Examples

open Cslib.Logic.PL

def oneSide : Boundary := ((1,true),[(2,true)],[])
def mixed : Boundary := ((1,true),[(2,true)],[(2,true)])

theorem matched_disappears :
    source 0 oneSide.1 oneSide.2.1 oneSide.2.2 = GuardWitnessCover.Examples.matched ∧
      capped (oneSide,0) = some [] := by
  decide +kernel

theorem mixed_signs_share_a_pivot :
    (summary mixed.1 mixed.2.1 mixed.2.2).map List.dedup =
      ([[(1,true),(2,true)],[(1,false),(2,false)]] : CNF Nat) ∧
      evalFiber (oneSide,[1,2]) = true ∧ evalFiber (mixed,[1,2]) = false ∧
      evalFiber (mixed,[1]) = true := by
  decide +kernel

def disjoint : Boundary := ((1,true),positive [2,3,4],positive [5,6,7])

theorem disjoint_product_budget :
    (source 0 disjoint.1 disjoint.2.1 disjoint.2.2).length = 12 ∧
      capped (disjoint,12) = none ∧ (capped (disjoint,18)).map List.length = some 18 ∧
      evalFiber (disjoint,[1,2,5]) = false ∧ evalFiber (disjoint,[1,5]) = true := by
  decide +kernel

theorem disjoint_impossible_same_budget : ¬ ∃ g : CNF Nat, g.length ≤ 12 ∧
    (∀ c ∈ g, c.length ≤ 3) ∧ (∀ x, g.eval x = true ↔ ∃ bit : Bool,
      (source 0 disjoint.1 disjoint.2.1 disjoint.2.2).eval (Function.update x 0 bit) = true) := by
  have apart : ∀ v ∈ ([2,3,4] : List Nat), v ∉ ([5,6,7] : List Nat) := by
    intro v hv
    simp at hv ⊢
    omega
  intro possible
  have impossible := (optimal_projection_cap 0 1 [2,3,4] [5,6,7] 12 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) apart).mp possible
  exact (by decide : ¬ 18 ≤ 12) impossible

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorStar.Examples
