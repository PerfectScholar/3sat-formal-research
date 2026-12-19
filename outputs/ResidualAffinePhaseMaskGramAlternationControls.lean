import ResidualAffinePhaseMaskGramAlternationPack
import ResidualAffinePhaseMaskGramDifferenceControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open Difference.Controls (frame clauses gateHole restored smallCube weightOne weight_one_has_no_alternation)

set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

theorem run_boolean (P : Equations) (cs : CNF Nat) : BooleanTable (run P cs) := by
  classical
  intro a
  rw [run_value]
  by_cases on : P.Holds a <;> cases cs.eval a <;> simp [indicator,on]

theorem flipped_representation (a : Assignment) :
    alternates [frame,gateHole,restored] a ↔ value a (run frame (clauses false)) ≠ 0 := by
  classical
  have gate : gateHole.Holds a → frame.Holds a :=
    fun on => ((AffineRelativeBasis.holds_append ..).mp on).2
  have last : restored.Holds a → gateHole.Holds a :=
    fun on => ((AffineRelativeBasis.holds_append ..).mp on).2
  rw [Difference.Controls.flipped_has_three_nested_terms,value_append,shell_value,value_single]
  by_cases p : frame.Holds a <;> by_cases q : gateHole.Holds a <;> by_cases r : restored.Holds a
  all_goals first
    | exact (p (gate q)).elim
    | exact (q (last r)).elim
    | simp [alternates,indicator,p,q,r]

theorem recovers_flipped : ∃ xs, recover (run frame (clauses false)) = some xs :=
  recover_complete (run_boolean _ _) flipped_representation

theorem refuses_small_cube : recover smallCube = none := by
  cases h : recover smallCube with
  | none => rfl
  | some xs => exact (weight_one_has_no_alternation xs (recover_exact (run_boolean _ _) h)).elim

-- The same flipped input refused by the one-hole route now has three rows.
#guard (Difference.recognize (run frame (clauses false),1)).isNone
#guard (pack (run frame (clauses false))).map List.length == some 3
#guard (pack smallCube).isNone
#guard (encTable (run frame (clauses false))).length == 4025
#guard ((pack (run frame (clauses false))).map fun ts => (encTable ts).length) == some 1145

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Controls
