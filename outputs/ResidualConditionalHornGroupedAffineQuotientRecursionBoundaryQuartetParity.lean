import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryParityChain
import ResidualSeedAutarkyCompactBoundaryTablesQuartetParitySolve

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryQuartetParity

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

open SeedAutarky.Compact.BoundaryProjection.Tables

set_option maxRecDepth 22000
set_option maxHeartbeats 550000
attribute [local irreducible] QuartetParity.sat BoundaryParityChain.stage

def stageUsing (direct ask : Rows → Option Bool) (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then
    (direct f).orElse fun _ => BoundaryParityChain.stage ask f
  else none

def runUsing (direct : Rows → Option Bool) : Nat → Rows → Option Bool
  | 0 => stageUsing direct (fun _ => none)
  | n+1 => stageUsing direct (runUsing direct n)

private theorem stage_width {direct ask : Rows → Option Bool} {f : Rows} {b : Bool}
    (hit : stageUsing direct ask f = some b) : WidthThree f := by
  unfold stageUsing at hit
  split at hit
  next valid => exact fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
  · contradiction

private theorem stage_of_width {direct : Rows → Option Bool} {f : Rows} (width : WidthThree f) (ask : Rows → Option Bool) :
    stageUsing direct ask f =
      (direct f).orElse (fun _ => BoundaryParityChain.stage ask f) :=
  ite_eq_left (List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr)))

private theorem stage_sound {direct ask : Rows → Option Bool} (valid : Sound direct)
    (safe : Sound ask) : Sound (stageUsing direct ask) := by
  intro f b hit
  rw [stage_of_width (stage_width (ask := ask) (f := f) (b := b) hit) ask] at hit
  cases check : direct f with
  | none =>
    have found : BoundaryParityChain.stage ask f = some b := by
      simpa only [check,Option.orElse_none] using hit
    exact BoundaryParityChain.stage_sound (ask := ask) safe (f := f) (b := b) found
  | some answer =>
    have same : answer = b := Option.some.inj (by simpa only [check,Option.orElse_some] using hit)
    subst answer
    exact valid check

attribute [local irreducible] stageUsing in
theorem runUsing_sound {direct : Rows → Option Bool} (valid : Sound direct) (n : Nat) : Sound (runUsing direct n) := by
  induction n with
  | zero => exact stage_sound valid (fun {_ _} no => by contradiction)
  | succ n ih => exact stage_sound valid ih

theorem runUsing_exact {direct : Rows → Option Bool} (valid : Sound direct)
    {n : Nat} {f : Rows} {b : Bool} (hit : runUsing direct n f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have width : WidthThree f := by
    cases n with
    | zero => exact stage_width (ask := fun _ => none) (f := f) hit
    | succ n => exact stage_width (ask := runUsing direct n) (f := f) hit
  exact (runUsing_sound valid n (f := f) (b := b) hit).trans (and_iff_right width).symm

private theorem stage_from_fallback {direct ask : Rows → Option Bool} {f : Rows} (width : WidthThree f)
    (covered : (Components.splitStage ask (BoundaryTablesPreprocess.reduce f)).isSome = true) :
    (stageUsing direct ask f).isSome = true := by
  rw [stage_of_width (direct := direct) width]
  cases direct f with
  | none => exact BoundaryParityChain.stage_from_fallback (ask := ask) (f := f) width covered
  | some b => rfl

attribute [local irreducible] stageUsing BoundaryTablesPreprocess.reduce rewritten rank in
theorem runUsing_total_by_parts {direct : Rows → Option Bool} {n : Nat} {f : Rows} (width : WidthThree f)
    (bound : ∀ g ∈ parts (BoundaryTablesPreprocess.reduce f),rank g ≤ n) : (runUsing direct n f).isSome = true := by
  let p := BoundaryTablesPreprocess.preprocessor
  induction n generalizing f with
  | zero =>
    change (stageUsing direct (fun _ => none) f).isSome = true
    apply stage_from_fallback (direct := direct) (ask := fun _ => none) (f := f) width
    refine Components.splitStage_total_of_children (ask := fun _ => none)
      (f := BoundaryTablesPreprocess.reduce f) (p.reduce_width width) ?_
    intro g chosen h selectedHere
    have zeroCount := (child_count (Components.part_width (p.reduce_width width) chosen)).trans (bound g chosen)
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zeroCount)
    rw [empty] at selectedHere
    contradiction
  | succ n ih =>
    change (stageUsing direct (runUsing direct n) f).isSome = true
    apply stage_from_fallback (direct := direct) (ask := runUsing direct n) (f := f) width
    refine Components.splitStage_total_of_children (ask := runUsing direct n)
      (f := BoundaryTablesPreprocess.reduce f) (p.reduce_width width) ?_
    intro g chosen h selectedHere
    have localWidth := Components.part_width (p.reduce_width width) chosen
    let child := rewritten g h
    have descend : rank child ≤ n :=
      Nat.le_of_lt_succ ((child_rank_lt localWidth selectedHere).trans_le (bound g chosen))
    have reducedBound : rank (BoundaryTablesPreprocess.reduce child) ≤ n :=
      (p.reduce_rank child).trans descend
    refine ih (f := child) (child_width localWidth h) ?_
    intro piece chosenPiece
    exact (Components.part_rank_le (f := BoundaryTablesPreprocess.reduce child)
      (g := piece) chosenPiece).trans reducedBound

def solveUsing (direct : Rows → Option Bool) (f : Rows) : Bool := (runUsing direct (rank f) f).getD false

attribute [local irreducible] runUsing rank in
theorem solveUsing_exact {direct : Rows → Option Bool} (valid : Sound direct) (f : Rows) :
    solveUsing direct f = true ↔ f ∈ ThreeSAT := by
  unfold solveUsing
  cases hit : runUsing direct (rank f) f with
  | none =>
    refine iff_of_false Bool.false_ne_true ?_
    intro valid
    have nonempty := runUsing_total_by_parts (direct := direct) valid.1 (fun _ piece =>
      (Components.part_rank_le piece).trans (BoundaryTablesPreprocess.preprocessor.reduce_rank f))
    simp [hit] at nonempty
  | some b => exact runUsing_exact valid hit

private theorem quartetSound : Sound QuartetParity.sat :=
  fun {_ _} => QuartetParity.sat_exact

def stage (ask : Rows → Option Bool) : Rows → Option Bool := stageUsing QuartetParity.sat ask

def run : Nat → Rows → Option Bool := runUsing QuartetParity.sat

theorem run_sound (n : Nat) : Sound (run n) := runUsing_sound quartetSound n

theorem run_exact {n : Nat} {f : Rows} {b : Bool} (hit : run n f = some b) :
    b = true ↔ f ∈ ThreeSAT := runUsing_exact quartetSound hit

theorem run_total_by_parts {n : Nat} {f : Rows} (width : WidthThree f)
    (bound : ∀ g ∈ parts (BoundaryTablesPreprocess.reduce f),rank g ≤ n) :
    (run n f).isSome = true := runUsing_total_by_parts width bound

def solve : Rows → Bool := solveUsing QuartetParity.sat

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := solveUsing_exact quartetSound f

#print axioms runUsing_sound
#print axioms runUsing_exact
#print axioms runUsing_total_by_parts
#print axioms solveUsing_exact

#print axioms run_sound
#print axioms run_exact
#print axioms run_total_by_parts
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryQuartetParity
