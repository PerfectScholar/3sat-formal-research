import ResidualPositiveWitnessActualCoverageProjection

/-! The genuinely unresolved terminal formulas retain both signs and have a ternary row. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity
open Padding (Gadget)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
  (gate table raw_gate decidePrepared)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases
  (refineRows)

set_option maxHeartbeats 1300000

local notation "runCover" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.run
local notation "attemptCover" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.attempt
local notation "decideCore" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.decideCore
local notation "decideBatch" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.decideCore
local notation "tailFinish" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.finish

private theorem attempt_none_of_run_none (cap : Nat) (q : SignQuery) (reply : runCover cap q = none) :
    attemptCover cap q = none := by
  cases attempt : attemptCover cap q with
  | none => rfl
  | some b =>
    rw [CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.run,
      attempt] at reply
    change some b = none at reply
    cases reply

theorem unresolved_terminal_none {g : Gadget} {f : CNF Nat} (openCase : hardCoveringResult g f = none) :
    tailFinish (projectedHardResidual g f) = none := by
  let src := Barrier.source f
  let q := OccurrenceComponentCount.image (encode g src)
  let core := refineRows (table q)
  have valid := (Barrier.source_shape f).1
  have widths : ∀ r ∈ OccurrenceComponentCount.normalize (encode g src),r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r used => ((encode_shape g valid).1.1 r used).1.le)
  have passed : gate q (table q) = true := raw_gate widths
  have noAttempt : attemptCover g.formula.numVars q = none :=
    attempt_none_of_run_none _ _ openCase
  have noCore : decideCore g.formula.numVars core = none := by
    simpa only [CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.attempt,
      ite_eq_left passed] using noAttempt
  have reaches :=
    CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.unresolved_reaches_projection noCore
  exact reaches

private theorem bounded_resolved {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 2) :
    ∃ b,tailFinish f = some b := by
  let normal := CoverageAnchors.SharedPhases.DoublePhases.stabilize f
  have noWide : CoverageAnchors.SharedPhases.DoublePhases.wideRows f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    simp [Nat.not_lt_of_ge (small r used)]
  have same : normal = f := by
    simp [normal,CoverageAnchors.SharedPhases.DoublePhases.stabilize,
      CoverageAnchors.SharedPhases.DoublePhases.wideCount,noWide]
  have checked : f.all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r used => decide_eq_true (small r used))
  have first : decidePrepared normal = some (TwoSAT.solve f) := by
    rw [same,decidePrepared,ite_eq_left checked]
  have final : decideBatch f = some (TwoSAT.solve f) :=
    CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.decide_core_retains first
  by_cases bad : Probe.emptyRow f = true
  · exact ⟨false,by
      rw [CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.finish,ite_eq_left bad]⟩
  · exact ⟨_,by rw [CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.finish,
      ite_eq_right bad,final]⟩

theorem unresolved_terminal_shape {g : Gadget} {f : CNF Nat} (openCase : hardCoveringResult g f = none) :
    (∀ r ∈ projectedHardResidual g f,r.length = 2 ∨ r.length = 3) ∧
      (∃ r ∈ projectedHardResidual g f,r.length = 3) ∧ PureSweep.BothSigns (projectedHardResidual g f) := by
  let terminal := projectedHardResidual g f
  have unresolved : tailFinish terminal = none := unresolved_terminal_none openCase
  have noEmpty : [] ∉ terminal := by
    intro empty
    have bad := (Probe.emptyRow_iff _).mpr empty
    simp only [CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.finish,
      ite_eq_left bad,reduceCtorEq] at unresolved
  have rowShape (r : Clause Nat) (on : r ∈ terminal) : r.length = 2 ∨ r.length = 3 := by
    have bound := projected_hard_width g f r on
    have notUnit := projected_hard_no_unit g f r on
    have positive := List.length_pos_of_ne_nil (fun eq => noEmpty (eq ▸ on))
    omega
  refine ⟨rowShape,?_,projected_hard_both g f⟩
  by_contra missing
  have small (r : Clause Nat) (on : r ∈ terminal) : r.length ≤ 2 :=
    (rowShape r on).elim (fun two => two.le) (fun three => (missing ⟨r,on,three⟩).elim)
  obtain ⟨b,done⟩ := bounded_resolved small
  rw [done] at unresolved
  contradiction

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
