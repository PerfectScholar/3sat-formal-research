import ModThreeMixedDemandRawBarrier
import ReplayDemandRawImage1770

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 1450000
set_option maxRecDepth 15500
attribute [local irreducible] DemandFunction.solve

theorem some_sat_unresolved : ∃ f : CNF Nat,
    Sat (reduceRaw f) ∧ DemandFunction.solve (reduceRaw f) = none :=
  ⟨_,sat_control,reduceRaw_unresolved _⟩

theorem some_unsat_unresolved : ∃ f : CNF Nat,
    ¬ Sat (reduceRaw f) ∧ DemandFunction.solve (reduceRaw f) = none :=
  ⟨_,unsat_control,reduceRaw_unresolved _⟩

theorem no_default_for_raw_image (fallback : Bool) : ¬ ∀ f : CNF Nat,
    (DemandFunction.solve (reduceRaw f)).getD fallback = true ↔ Sat (reduceRaw f) := by
  intro correct
  cases fallback
  · obtain ⟨f,sat,miss⟩ := some_sat_unresolved
    have test := (correct f).mpr sat
    simp [miss] at test
  · obtain ⟨f,unsat,miss⟩ := some_unsat_unresolved
    exact unsat ((correct f).mp (by simp [miss]))

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage.Replay
