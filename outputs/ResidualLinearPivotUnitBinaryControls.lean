import ResidualLinearPivotUnitBinaryNative

namespace CanonicalResidual.LinearPivotUnitBinary.Controls

open Cslib.Logic.PL
open ProjectionWidth ProjectionWidth.RelativeBorder
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel
open CanonicalResidual.TwoTerminal.SignedIncidence

set_option maxRecDepth 13000
set_option maxHeartbeats 6200000

def anchor : Row := [(0,true),(1,true),(2,true)]
def target : Row := [(0,true),(1,true)]

def fixture (flipped : Bool) : CNF Nat :=
  [anchor,[(0,true),(3,true),(4,false)],[(1,true),(3,true),(5,false)],
    [(2,false),(3,false),(6,true)],[(2,false),(4,true),(5,true)],
    [(1,true),(4,false),(6,false)],[(0,true),(5,flipped),(6,false)]]

theorem same_unsigned : (fixture false).map (List.map Prod.fst) = (fixture true).map (List.map Prod.fst) := rfl

theorem fixtures_linear (flipped : Bool) : HornPair.LinearThree (fixture flipped) := by
  constructor
  · intro r hr
    simp [fixture,anchor] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases flipped <;> decide +kernel
  · intro r hr s hs apart
    simp [fixture,anchor] at hr hs
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | (cases flipped <;> decide +kernel)

theorem fixtures_common_fixed (flipped : Bool) : Twin.BinaryConsequences.CommonFixed (fixture flipped) := by
  have nodup : (fixture flipped).Nodup := by cases flipped <;> decide +kernel
  have empty : inside (fixture flipped) = [] := by cases flipped <;> decide +kernel
  exact Twin.BinaryConsequences.from_incidence_core ⟨fixture flipped,fixtures_linear flipped,nodup,empty⟩

theorem old_probe_misses (flipped : Bool) :
    ClauseRefutation.refutes (fixture flipped) [(0,false),(1,false)] = false := by
  cases flipped <;> decide +kernel

theorem new_probe_separates (flipped : Bool) :
    refutes ((incident (fixture flipped,anchor),anchor),(2,true)) = !flipped := by
  cases flipped <;> decide +kernel

theorem binary_core_replay (flipped : Bool) : (incident (fixture flipped,anchor)).restrictList (pins (anchor,(2,true))) =
    [[(3,true),(4,false)],[(3,true),(5,false)],[(3,false),(6,true)],[(4,true),(5,true)],
      [(4,false),(6,false)],[(5,flipped),(6,false)]] := by
  cases flipped <;> decide +kernel

theorem actual_shortening (flipped : Bool) :
    shorten (fixture flipped) anchor = if flipped then anchor else target := by
  cases flipped <;> decide +kernel

theorem original_entails_target (a : Nat → Bool) (model : (fixture false).eval a = true) : target.eval a = true :=
  refutes_imp_body (by simp [fixture] : anchor ∈ fixture false) (by simp [anchor] : (2,true) ∈ anchor)
    (new_probe_separates false) model

theorem original_has_model : (fixture false).Satisfiable := ⟨fun v => v == 0,by decide +kernel⟩

theorem flipped_falsifies_target : ∃ a : Nat → Bool, (fixture true).eval a = true ∧ target.eval a = false :=
  ⟨fun v => ([2,3,5,6] : List Nat).contains v,by decide +kernel⟩

private def repairUnderPins (i : Fin 7) : List Nat :=
  ([[],[2,4],[2,5],[2,3,4],[2],[2,3,4,6],[2,3,5,6]] : List (List Nat))[i]

theorem every_row_needed (i : Fin 7) :
    ∃ a : Nat → Bool, CNF.eval a ((fixture false).eraseIdx i.val) = true ∧ target.eval a = false := by
  refine ⟨fun v => (repairUnderPins i).contains v,?_⟩
  fin_cases i <;> decide +kernel

theorem shrinks_common_fixed : Minimum.bits (sweep (fixture false)) < Minimum.bits (fixture false) := by
  apply sweep_decreases
  intro equal
  have first := congrArg (List.head?) equal
  change some (shorten (fixture false) anchor) = some anchor at first
  rw [actual_shortening false] at first
  exact (by decide : some target ≠ some anchor) first

end CanonicalResidual.LinearPivotUnitBinary.Controls
