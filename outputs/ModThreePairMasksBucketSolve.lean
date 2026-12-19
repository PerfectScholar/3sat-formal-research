import ModThreePairMasksBucket

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket

open Cslib.Logic.PL Signatures
open CoordinateMasks (BooleanSat coordinates)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1600000

def finishTrimmed (n : Nat) (rows : System) : Option Bool :=
  (PairMasks.verdict rows).orElse fun _ => resolve n rows

def finish (n : Nat) (rows : System) : Option Bool :=
  (PairMasks.verdict rows).orElse fun _ => finishTrimmed n (Peel.trim n rows)

def fallback (n : Nat) (rows : System) : Option Bool :=
  let oracle := GuardImplicationTable.build (Contract.core rows)
  if oracle.1 then some false else finish n (Contract.reduce n rows oracle)

def verdict (n : Nat) (rows : System) : Option Bool :=
  (PairMasks.verdict rows).orElse fun _ => fallback n rows

def solve (q : Input) : Option Bool :=
  if checks q then (prepare q).elim (some false) (fun ps => verdict q.width (coordinates q.width ps))
  else none

theorem finish_trimmed_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : finishTrimmed n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : PairMasks.verdict rows with
  | none => exact resolve_exact size (by simpa [finishTrimmed,old] using hit)
  | some v => exact PairMasks.verdict_exact size ((show v = b by simpa [finishTrimmed,old] using hit) ▸ old)

theorem finish_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : finish n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : PairMasks.verdict rows with
  | none =>
    have wide : Width n (Peel.trim n rows) := fun r hr => size r ((Peel.trim_sublist n rows).subset hr)
    exact (finish_trimmed_exact wide (by simpa [finish,old] using hit)).trans (Peel.trim_exact size)
  | some v => exact PairMasks.verdict_exact size ((show v = b by simpa [finish,old] using hit) ▸ old)

theorem finish_retains {n : Nat} {rows : System} {b : Bool} (old : Peel.finish n rows = some b) :
    finish n rows = some b := by
  cases h : PairMasks.verdict rows with
  | none =>
    have earlier : PairMasks.verdict (Peel.trim n rows) = some b := by simpa [Peel.finish,h] using old
    simp [finish,h,finishTrimmed,earlier]
  | some v => simpa [finish,Peel.finish,h] using old

theorem fallback_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : fallback n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  let oracle := GuardImplicationTable.build (Contract.core rows)
  by_cases clash : oracle.1 = true
  · have won : Peel.fallback n rows = some b := by
      simpa [Peel.fallback,fallback,clash,oracle] using hit
    exact Peel.fallback_exact size won
  · have won : finish n (Contract.reduce n rows oracle) = some b := by
      simpa [fallback,oracle,clash] using hit
    exact (finish_exact (Contract.reduce_width n rows oracle) won).trans (Contract.reduce_exact size)

theorem fallback_retains {n : Nat} {rows : System} {b : Bool}
    (old : Peel.fallback n rows = some b) : fallback n rows = some b := by
  let oracle := GuardImplicationTable.build (Contract.core rows)
  by_cases clash : oracle.1 = true
  · simpa [Peel.fallback,fallback,oracle,clash] using old
  · have won : Peel.finish n (Contract.reduce n rows oracle) = some b := by
      simpa [Peel.fallback,oracle,clash] using old
    simpa [fallback,oracle,clash] using finish_retains won

theorem verdict_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : verdict n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : PairMasks.verdict rows with
  | none => exact fallback_exact size (by simpa [verdict,old] using hit)
  | some v => exact PairMasks.verdict_exact size ((show v = b by simpa [verdict,old] using hit) ▸ old)

theorem verdict_retains {n : Nat} {rows : System} {b : Bool}
    (old : Peel.verdict n rows = some b) : verdict n rows = some b := by
  cases hit : PairMasks.verdict rows with
  | none =>
    have won : Peel.fallback n rows = some b := by simpa [Peel.verdict,hit] using old
    simpa [verdict,hit] using fallback_retains won
  | some c => simpa [verdict,Peel.verdict,hit] using old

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
    · exact Peel.solve_exact (by simpa [Peel.solve,checked,prepare_exact q width,live] using hit)
  · simp at hit

theorem solve_retains {q : Input} {b : Bool} (old : Peel.solve q = some b) :
    solve q = some b := by
  by_cases checked : checks q = true
  · cases ready : prepare q with
    | none => simpa [Peel.solve,solve,checked,ready] using old
    | some ps =>
      have won : Peel.verdict q.width (coordinates q.width ps) = some b := by
        simpa [Peel.solve,checked,ready] using old
      simpa [solve,checked,ready] using verdict_retains won
  · simp [Peel.solve,checked] at old

end CanonicalResidual.ModThreeDense.PairMasks.Bucket
