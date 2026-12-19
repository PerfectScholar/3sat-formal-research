import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryTables
import ResidualSeedAutarkyCompactBoundaryTablesParityChain

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryParityChain

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

open SeedAutarky.Compact.BoundaryProjection.Tables

set_option maxRecDepth 22000
set_option maxHeartbeats 4550000
attribute [local irreducible] ParityChain.sat Components.splitStage BoundaryTablesPreprocess.reduce

def stage (ask : Rows → Option Bool) (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then
    (ParityChain.sat f).orElse fun _ => Components.splitStage ask (BoundaryTablesPreprocess.reduce f)
  else none

def run : Nat → Rows → Option Bool
  | 0 => stage (fun _ => none)
  | n+1 => stage (run n)

private theorem stage_width {ask : Rows → Option Bool} {f : Rows} {b : Bool}
    (hit : stage ask f = some b) : WidthThree f := by
  unfold stage at hit
  split at hit
  next valid => exact fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
  · contradiction

private theorem stage_of_width {f : Rows} (width : WidthThree f) (ask : Rows → Option Bool) :
    stage ask f =
      (ParityChain.sat f).orElse (fun _ => Components.splitStage ask (BoundaryTablesPreprocess.reduce f)) :=
  ite_eq_left (List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr)))

theorem stage_sound {ask : Rows → Option Bool} (safe : Sound ask) : Sound (stage ask) := by
  intro f b hit
  rw [stage_of_width (stage_width hit) ask] at hit
  cases direct : ParityChain.sat f with
  | none =>
    have found : Components.splitStage ask (BoundaryTablesPreprocess.reduce f) = some b := by
      simpa only [direct,Option.orElse_none] using hit
    exact (Components.splitStage_sound safe found).trans (BoundaryTablesPreprocess.preprocessor.sat f)
  | some answer =>
    have same : answer = b := Option.some.inj (by simpa only [direct,Option.orElse_some] using hit)
    subst answer
    exact ParityChain.sat_exact direct

attribute [local irreducible] stage in
theorem run_sound (n : Nat) : Sound (run n) := by
  induction n with
  | zero => exact stage_sound (fun {_ _} no => by contradiction)
  | succ n ih => exact stage_sound ih

theorem run_exact {n : Nat} {f : Rows} {b : Bool} (hit : run n f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have width : WidthThree f := by
    cases n with
    | zero => exact stage_width (ask := fun _ => none) (f := f) hit
    | succ n => exact stage_width (ask := run n) (f := f) hit
  exact (run_sound n (f := f) hit).trans (and_iff_right width).symm

theorem stage_from_fallback {ask : Rows → Option Bool} {f : Rows} (width : WidthThree f)
    (covered : (Components.splitStage ask (BoundaryTablesPreprocess.reduce f)).isSome = true) :
    (stage ask f).isSome = true := by
  rw [stage_of_width width]
  cases direct : ParityChain.sat f with
  | none => exact covered
  | some b => rfl

theorem run_total_by_parts {n : Nat} {f : Rows} (width : WidthThree f)
    (bound : ∀ g ∈ parts (BoundaryTablesPreprocess.reduce f),rank g ≤ n) : (run n f).isSome = true := by
  let p := BoundaryTablesPreprocess.preprocessor
  induction n generalizing f with
  | zero =>
    change (stage (fun _ => none) f).isSome = true
    apply stage_from_fallback width
    apply Components.splitStage_total_of_children (p.reduce_width width)
    intro g chosen h selectedHere
    have zeroCount := (child_count (Components.part_width (p.reduce_width width) chosen)).trans (bound g chosen)
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zeroCount)
    rw [empty] at selectedHere
    contradiction
  | succ n ih =>
    change (stage (run n) f).isSome = true
    apply stage_from_fallback width
    apply Components.splitStage_total_of_children (p.reduce_width width)
    intro g chosen h selectedHere
    have localWidth := Components.part_width (p.reduce_width width) chosen
    have descend := Nat.le_of_lt_succ ((child_rank_lt localWidth selectedHere).trans_le (bound g chosen))
    exact ih (child_width localWidth h) (fun _ piece =>
      (Components.part_rank_le piece).trans ((p.reduce_rank _).trans descend))

def solve (f : Rows) : Bool := (run (rank f) f).getD false

attribute [local irreducible] run rank in
theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := by
  unfold solve
  cases hit : run (rank f) f with
  | none =>
    refine iff_of_false Bool.false_ne_true ?_
    intro valid
    have nonempty := run_total_by_parts valid.1 (fun _ piece =>
      (Components.part_rank_le piece).trans (BoundaryTablesPreprocess.preprocessor.reduce_rank f))
    simp [hit] at nonempty
  | some b => exact run_exact hit

#print axioms stage_sound
#print axioms stage_from_fallback
#print axioms run_sound
#print axioms run_exact
#print axioms run_total_by_parts
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryParityChain
