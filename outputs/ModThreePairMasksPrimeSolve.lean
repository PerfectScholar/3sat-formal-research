import ModThreePairMasksHornFast
import ModThreePairMasksParallelPivotSolve
import ModThreePairMasksPlanePivotSolve
import ModThreeResidueLayoutNative
import ModThreeResidueSelectionNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime

open Cslib.Logic.PL Signatures
open CoordinateMasks (BooleanSat coordinates)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1600000

def finishLocal (n : Nat) (rows : System) : Option Bool :=
  (Bucket.Relative.finishTrimmed n rows).orElse fun _ => Threshold.fast rows

def finishTrimmed (n : Nat) (rows : System) : Option Bool :=
  (finishLocal n rows).orElse fun _ => ParallelPivot.solve n rows

def finishThroughPlane (n : Nat) (rows : System) : Option Bool :=
  (finishTrimmed n rows).orElse fun _ => PlanePivot.solve n rows

def finish (n : Nat) (rows : System) : Option Bool :=
  (PairMasks.verdict rows).orElse fun _ => finishThroughPlane n (Peel.trim n rows)

def finishWithLayout (n : Nat) (rows : System) : Option Bool :=
  (finish n rows).orElse fun _ => ResidueLayout.solve n (Peel.trim n rows)

def finishWithSelection (n : Nat) (rows : System) : Option Bool :=
  (finishWithLayout n rows).orElse fun _ => ResidueLayout.Selection.solve n (Peel.trim n rows)

def fallback (n : Nat) (rows : System) : Option Bool :=
  let oracle := GuardImplicationTable.build (Contract.core rows)
  if oracle.1 then some false else finishWithSelection n (Contract.reduce n rows oracle)

def verdict (n : Nat) (rows : System) : Option Bool :=
  (PairMasks.verdict rows).orElse fun _ => fallback n rows

def solve (q : Input) : Option Bool :=
  if checks q then (prepare q).elim (some false) (fun ps => verdict q.width (coordinates q.width ps))
  else none

theorem finish_local_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : finishLocal n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : Bucket.Relative.finishTrimmed n rows with
  | none =>
    have got : Threshold.fast rows = some b := by simpa [finishLocal,old] using hit
    exact Threshold.fast_exact size got
  | some v =>
    have same : v = b := by simpa [finishLocal,old] using hit
    exact Bucket.Relative.finish_trimmed_exact size (same ▸ old)

theorem finish_trimmed_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : finishTrimmed n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : finishLocal n rows with
  | none => exact ParallelPivot.solve_exact size (by simpa [finishTrimmed,old] using hit)
  | some _ => exact finish_local_exact size (by simpa [finishTrimmed,old] using hit)

theorem finish_trimmed_retains {n : Nat} {rows : System} {b : Bool}
    (old : finishLocal n rows = some b) : finishTrimmed n rows = some b := by
  simp [finishTrimmed,old]

theorem finish_through_plane_exact {n : Nat} {rows : System} {b : Bool} (size : Width n rows)
    (hit : finishThroughPlane n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : finishTrimmed n rows with
  | none => exact PlanePivot.solve_exact size (by simpa [finishThroughPlane,old] using hit)
  | some _ => exact finish_trimmed_exact size (by simpa [finishThroughPlane,old] using hit)

theorem finish_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : finish n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : PairMasks.verdict rows with
  | none =>
    have wide : Width n (Peel.trim n rows) := fun r hr => size r ((Peel.trim_sublist n rows).subset hr)
    exact (finish_through_plane_exact wide (by simpa [finish,old] using hit)).trans (Peel.trim_exact size)
  | some v => exact PairMasks.verdict_exact size ((show v = b by simpa [finish,old] using hit) ▸ old)

theorem finish_retains {n : Nat} {rows : System} {b : Bool} (old : Bucket.Relative.finish n rows = some b) :
    finish n rows = some b := by
  cases h : PairMasks.verdict rows with
  | none =>
    have earlier : Bucket.Relative.finishTrimmed n (Peel.trim n rows) = some b := by simpa [Bucket.Relative.finish,h] using old
    simp [finish,h,finishThroughPlane,finishTrimmed,finishLocal,earlier]
  | some v => simpa [finish,Bucket.Relative.finish,h] using old

theorem finish_with_layout_exact {n : Nat} {rows : System} {b : Bool} (size : Width n rows)
    (hit : finishWithLayout n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : finish n rows with
  | none =>
    have dims : Width n (Peel.trim n rows) := fun r hr => size r ((Peel.trim_sublist n rows).subset hr)
    have new : ResidueLayout.solve n (Peel.trim n rows) = some b := by simpa [finishWithLayout,old] using hit
    exact (ResidueLayout.solve_exact dims new).trans (Peel.trim_exact size)
  | some _ => exact finish_exact size (by simpa [finishWithLayout,old] using hit)

theorem finish_with_layout_retains {n : Nat} {rows : System} {b : Bool} (old : finish n rows = some b) :
    finishWithLayout n rows = some b := by
  simp [finishWithLayout,old]

theorem finish_with_selection_exact {n : Nat} {rows : System} {b : Bool} (size : Width n rows)
    (hit : finishWithSelection n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : finishWithLayout n rows with
  | none =>
    have dims : Width n (Peel.trim n rows) := fun r hr => size r ((Peel.trim_sublist n rows).subset hr)
    have new : ResidueLayout.Selection.solve n (Peel.trim n rows) = some b := by
      simpa [finishWithSelection,old] using hit
    exact (ResidueLayout.Selection.solve_exact dims new).trans (Peel.trim_exact size)
  | some _ => exact finish_with_layout_exact size (by simpa [finishWithSelection,old] using hit)

theorem finish_with_selection_retains {n : Nat} {rows : System} {b : Bool}
    (old : finishWithLayout n rows = some b) : finishWithSelection n rows = some b := by
  simp [finishWithSelection,old]

theorem fallback_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : fallback n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  let oracle := GuardImplicationTable.build (Contract.core rows)
  by_cases clash : oracle.1 = true
  · have won : Bucket.Relative.fallback n rows = some b := by
      simpa [Bucket.Relative.fallback,fallback,clash,oracle] using hit
    exact Bucket.Relative.fallback_exact size won
  · have won : finishWithSelection n (Contract.reduce n rows oracle) = some b := by
      simpa [fallback,oracle,clash] using hit
    exact (finish_with_selection_exact (Contract.reduce_width n rows oracle) won).trans (Contract.reduce_exact size)

theorem fallback_retains {n : Nat} {rows : System} {b : Bool}
    (old : Bucket.Relative.fallback n rows = some b) : fallback n rows = some b := by
  let oracle := GuardImplicationTable.build (Contract.core rows)
  by_cases clash : oracle.1 = true
  · simpa [Bucket.Relative.fallback,fallback,oracle,clash] using old
  · have won : Bucket.Relative.finish n (Contract.reduce n rows oracle) = some b := by
      simpa [Bucket.Relative.fallback,oracle,clash] using old
    simpa [fallback,oracle,clash] using finish_with_selection_retains (finish_with_layout_retains (finish_retains won))

theorem verdict_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : verdict n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : PairMasks.verdict rows with
  | none => exact fallback_exact size (by simpa [verdict,old] using hit)
  | some v => exact PairMasks.verdict_exact size ((show v = b by simpa [verdict,old] using hit) ▸ old)

theorem verdict_retains {n : Nat} {rows : System} {b : Bool}
    (old : Bucket.Relative.verdict n rows = some b) : verdict n rows = some b := by
  cases hit : PairMasks.verdict rows with
  | none =>
    have won : Bucket.Relative.fallback n rows = some b := by simpa [Bucket.Relative.verdict,hit] using old
    simpa [verdict,hit] using fallback_retains won
  | some c => simpa [verdict,Bucket.Relative.verdict,hit] using old

theorem solve_exact {q : Input} {b : Bool} (hit : solve q = some b) :
    b = true ↔ BooleanSat q := by
  unfold solve at hit
  split at hit
  · rename_i checked
    have width : Width q.width q.rows := by simpa only [checks,Width,List.all_eq_true,beq_iff_eq] using checked
    rw [prepare_exact q width] at hit
    by_cases live : ModThreeDense.decide q = true
    · have yes := ((decide_exact q).mp live).2
      have won : verdict q.width (coordinates q.width (trace q.width q.rows)) = some b := by
        simpa only [ite_eq_left live,Option.elim_some] using hit
      exact (verdict_exact (coordinate_width q.width q.rows) won).trans (boolean_coordinates_exact width yes)
    · exact Bucket.Relative.solve_exact (by simpa [Bucket.Relative.solve,checked,prepare_exact q width,live] using hit)
  · simp at hit

theorem solve_retains {q : Input} {b : Bool} (old : Bucket.Relative.solve q = some b) :
    solve q = some b := by
  by_cases checked : checks q = true
  · cases ready : prepare q with
    | none => simpa [Bucket.Relative.solve,solve,checked,ready] using old
    | some ps =>
      have won : Bucket.Relative.verdict q.width (coordinates q.width ps) = some b := by
        simpa [Bucket.Relative.solve,checked,ready] using old
      simpa [solve,checked,ready] using verdict_retains won
  · simp [Bucket.Relative.solve,checked] at old

end CanonicalResidual.ModThreeDense.PairMasks.Prime
