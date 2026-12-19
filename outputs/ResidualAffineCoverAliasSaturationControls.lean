import ResidualAffineCoverAliasSaturation

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.Controls

open Cslib.Logic.PL

set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

def delayedAlias : CNF Nat :=
  [[(0,true)],[(0,false),(1,false),(2,true)],[(0,false),(1,true),(2,false)],[(1,true),(2,true),(3,true)]]

def revealedAlias : CNF Nat :=
  [[(1,false),(2,true)],[(1,true),(2,false)],[(1,true),(2,true),(3,true)]]

def merged : CNF Nat := [[(1,true),(3,true)]]

theorem first_exposes_alias : quotient delayedAlias = revealedAlias := by decide +kernel

theorem second_merges_alias : quotient revealedAlias = merged := by decide +kernel

theorem merged_fixed : Fixed merged := by
  change quotient merged = merged
  decide +kernel

theorem one_round_insufficient : ¬ Fixed (quotient delayedAlias) := by
  rw [first_exposes_alias]
  change quotient revealedAlias ≠ revealedAlias
  rw [second_merges_alias]
  decide

def delayedPins : CNF Nat :=
  [[(0,true)],[(0,false),(2,true),(1,true)],[(0,false),(2,true),(1,false)],
    [(2,false),(4,true),(3,true)],[(2,false),(4,true),(3,false)]]

def revealedFirstPin : CNF Nat :=
  [[(2,true),(1,true)],[(2,true),(1,false)],[(2,false),(4,true),(3,true)],[(2,false),(4,true),(3,false)]]

def revealedSecondPin : CNF Nat := [[(4,true),(3,true)],[(4,true),(3,false)]]

theorem first_exposes_pin : quotient delayedPins = revealedFirstPin := by decide +kernel

theorem second_exposes_pin : quotient revealedFirstPin = revealedSecondPin := by decide +kernel

theorem third_clears_pins : quotient revealedSecondPin = [] := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.Controls
