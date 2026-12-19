import ResidualConditionalHornGroupedAffineQuotientRecursionFactoredNative
import ResidualSemanticSupportSignedSaturationSize

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

/-- A satisfiability-preserving row deletion applied before each component split. -/
structure Preprocessor where
  reduce : Rows → Rows
  sublist : ∀ f, (reduce f).Sublist f
  sat : ∀ f, (reduce f).Satisfiable ↔ f.Satisfiable

namespace Preprocessor

variable (p : Preprocessor)

theorem reduce_width {f : Rows} (width : WidthThree f) : WidthThree (p.reduce f) :=
  fun r seen => width r ((p.sublist f).subset seen)

theorem reduce_rank (f : Rows) : rank (p.reduce f) ≤ rank f :=
  SemanticSupport.SignedSaturation.wide_sublist (p.sublist f)

/-- Validate the source before reduction so a malformed row cannot be dropped silently. -/
def stage (ask : Rows → Option Bool) (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then Components.splitStage ask (p.reduce f) else none

private theorem stage_of_width {f : Rows} (width : WidthThree f) (ask : Rows → Option Bool) :
    p.stage ask f = Components.splitStage ask (p.reduce f) :=
  ite_eq_left (List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr)))

private theorem stage_width {ask : Rows → Option Bool} {f : Rows} {b : Bool}
    (hit : p.stage ask f = some b) : WidthThree f := by
  unfold stage at hit
  split at hit
  next valid => exact fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
  · contradiction

theorem stage_sound {ask : Rows → Option Bool} (safe : Sound ask) : Sound (p.stage ask) := by
  intro f b hit
  rw [p.stage_of_width (p.stage_width hit) ask] at hit
  exact (Components.splitStage_sound safe hit).trans (p.sat f)

theorem stage_exact {ask : Rows → Option Bool} (safe : Sound ask) {f : Rows} {b : Bool}
    (hit : p.stage ask f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (p.stage_sound safe hit).trans (and_iff_right (p.stage_width hit)).symm

def run : Nat → Rows → Option Bool
  | 0 => p.stage (fun _ => none)
  | n+1 => p.stage (run n)

attribute [local irreducible] stage in
theorem run_sound (n : Nat) : Sound (p.run n) := by
  induction n with
  | zero => exact p.stage_sound (fun {_ _} no => by contradiction)
  | succ n ih => exact p.stage_sound ih

theorem run_exact {n : Nat} {f : Rows} {b : Bool} (hit : p.run n f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases n with
  | zero => exact p.stage_exact (fun {_ _} no => by contradiction) hit
  | succ n => exact p.stage_exact (p.run_sound n) hit

theorem run_total_by_parts {n : Nat} {f : Rows} (width : WidthThree f)
    (bound : ∀ g ∈ parts (p.reduce f), rank g ≤ n) : (p.run n f).isSome = true := by
  induction n generalizing f with
  | zero =>
    change (p.stage (fun _ => none) f).isSome = true
    rw [p.stage_of_width width]
    apply Components.splitStage_total_of_children (p.reduce_width width)
    intro g chosen h selectedHere
    have zeroCount := (child_count (Components.part_width (p.reduce_width width) chosen)).trans
      (bound g chosen)
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zeroCount)
    rw [empty] at selectedHere
    contradiction
  | succ n ih =>
    change (p.stage (p.run n) f).isSome = true
    rw [p.stage_of_width width]
    apply Components.splitStage_total_of_children (p.reduce_width width)
    intro g chosen h selectedHere
    have localWidth := Components.part_width (p.reduce_width width) chosen
    have descend := Nat.le_of_lt_succ ((child_rank_lt localWidth selectedHere).trans_le
      (bound g chosen))
    exact ih (child_width localWidth h) (fun _ piece =>
      (Components.part_rank_le piece).trans ((p.reduce_rank _).trans descend))

theorem run_total {n : Nat} {f : Rows} (width : WidthThree f) (bound : rank f ≤ n) :
    (p.run n f).isSome = true :=
  p.run_total_by_parts width (fun _ piece =>
    (Components.part_rank_le piece).trans ((p.reduce_rank f).trans bound))

def requests (f : Rows) : List Rows := Components.splitRequests (p.reduce f)

theorem request_count {f : Rows} (width : WidthThree f) : (p.requests f).length ≤ rank f :=
  (Components.split_request_count (p.reduce_width width)).trans (p.reduce_rank f)

theorem stage_agrees {ask other : Rows → Option Bool} {f : Rows}
    (onRequests : ∀ g ∈ p.requests f, ask g = other g) : p.stage ask f = p.stage other f := by
  unfold stage
  split
  · exact Components.splitStage_agrees onRequests
  · rfl

def solve (f : Rows) : Bool := (p.run (rank f) f).getD false

attribute [local irreducible] run rank in
theorem solve_exact (f : Rows) : p.solve f = true ↔ f ∈ ThreeSAT := by
  unfold solve
  cases hit : p.run (rank f) f with
  | none =>
    refine iff_of_false Bool.false_ne_true ?_
    intro valid
    have nonempty := p.run_total valid.1 (Nat.le_refl _)
    simp [hit] at nonempty
  | some b => exact p.run_exact hit

attribute [local irreducible] ComputableInPolyTime in
theorem stage_poly (reduce_poly : ComputableInPolyTime p.reduce encCNF encCNF)
    {ask : Rows → Option Bool} (native : ComputableInPolyTime ask encCNF (encOption encBool)) :
    ComputableInPolyTime (p.stage ask) encCNF (encOption encBool) :=
  (computableInPolyTime_all_length_le 3).ite
    ((Components.splitStage_poly native).comp reduce_poly) (const none)

attribute [local irreducible] stage ComputableInPolyTime in
theorem run_poly (reduce_poly : ComputableInPolyTime p.reduce encCNF encCNF) (n : Nat) :
    ComputableInPolyTime (p.run n) encCNF (encOption encBool) := by
  induction n with
  | zero => exact p.stage_poly reduce_poly (const none)
  | succ n ih => exact p.stage_poly reduce_poly ih

#print axioms Preprocessor.run_total_by_parts
#print axioms Preprocessor.solve_exact
#print axioms Preprocessor.run_poly

end Preprocessor

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components
