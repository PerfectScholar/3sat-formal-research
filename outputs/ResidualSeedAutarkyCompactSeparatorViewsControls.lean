import ResidualSeedAutarkyCompactSeparatorViewsScan

namespace CanonicalResidual.SeedAutarky.Compact.SeparatorProjection.Controls

open Cslib.Logic.PL

set_option maxRecDepth 23500
set_option maxHeartbeats 14000000

def sourceFixture : CNF Nat :=
  [[(0,false)],[(0,true),(1,true),(2,true)],[(1,false),(2,false)],
    [(0,true),(3,true),(4,true)],[(3,false),(4,false)]]

private def sourceModel (v : Nat) : Bool := ([1,3] : List Nat).contains v

theorem source_clears_before_fallback : quotientStep sourceFixture = [] ∧ step sourceFixture = [] := by
  have ready : (route (prepare sourceFixture)).isSome = true := by decide +kernel
  have sat : sourceFixture.eval sourceModel = true := by decide +kernel
  cases chosen : route (prepare sourceFixture) with
  | none => simp [chosen] at ready
  | some index =>
    have empty := (separator_clears_iff chosen).mpr ⟨sourceModel,sat⟩
    exact ⟨empty,by unfold step; change (if (quotientStep sourceFixture).isEmpty then quotientStep sourceFixture else _) = _; rw [empty]; rfl⟩

#print axioms source_clears_before_fallback

end CanonicalResidual.SeedAutarky.Compact.SeparatorProjection.Controls
