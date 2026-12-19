import ModThreePairMasksPeel

namespace CanonicalResidual.ModThreeDense.PairMasks.Peel

open Cslib.Logic.PL Signatures
open CoordinateMasks (BooleanSat coordinates)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1550000

def finish (n : Nat) (rows : System) : Option Bool :=
  (PairMasks.verdict rows).orElse fun _ => PairMasks.verdict (trim n rows)

def fallback (n : Nat) (rows : System) : Option Bool :=
  let oracle := GuardImplicationTable.build (Contract.core rows)
  if oracle.1 then some false else finish n (Contract.reduce n rows oracle)

def verdict (n : Nat) (rows : System) : Option Bool :=
  (PairMasks.verdict rows).orElse fun _ => fallback n rows

def solve (q : Input) : Option Bool :=
  if checks q then (prepare q).elim (some false) (fun ps => verdict q.width (coordinates q.width ps))
  else none

theorem finish_exact {n : Nat} {rows : System} (width : Width n rows) {b : Bool}
    (hit : finish n rows = some b) : b = true ↔ Accepts n rows := by
  cases old : PairMasks.verdict rows with
  | none =>
    have wide : Width n (trim n rows) := fun r hr => width r ((trim_sublist n rows).subset hr)
    exact (PairMasks.verdict_exact wide (by simpa [finish,old] using hit)).trans (trim_exact width)
  | some v =>
    have same : v = b := by simpa [finish,old] using hit
    exact PairMasks.verdict_exact width (same ▸ old)

theorem finish_retains {n : Nat} {rows : System} {b : Bool} (old : PairMasks.verdict rows = some b) :
    finish n rows = some b := by simp [finish,old]

theorem fallback_exact {n : Nat} {rows : System} (width : Width n rows) {b : Bool}
    (hit : fallback n rows = some b) : b = true ↔ Accepts n rows := by
  let oracle := GuardImplicationTable.build (Contract.core rows)
  by_cases clash : oracle.1 = true
  · have won : Contract.fallback n rows = some b := by
      simpa [Contract.fallback,fallback,clash,oracle] using hit
    exact Contract.fallback_exact width won
  · have won : finish n (Contract.reduce n rows oracle) = some b := by
      simpa [fallback,oracle,clash] using hit
    exact (finish_exact (Contract.reduce_width n rows oracle) won).trans (Contract.reduce_exact width)

theorem fallback_retains {n : Nat} {rows : System} {b : Bool}
    (old : Contract.fallback n rows = some b) : fallback n rows = some b := by
  let oracle := GuardImplicationTable.build (Contract.core rows)
  by_cases clash : oracle.1 = true
  · simpa [Contract.fallback,fallback,oracle,clash] using old
  · have won : PairMasks.verdict (Contract.reduce n rows oracle) = some b := by
      simpa [Contract.fallback,oracle,clash] using old
    simpa [fallback,oracle,clash] using finish_retains (n := n) won

theorem verdict_exact {n : Nat} {rows : System} (width : Width n rows) {b : Bool}
    (hit : verdict n rows = some b) : b = true ↔ Accepts n rows := by
  cases old : PairMasks.verdict rows with
  | none => exact fallback_exact width (by simpa [verdict,old] using hit)
  | some c =>
    have same : c = b := by simpa [verdict,old] using hit
    exact PairMasks.verdict_exact width (same ▸ old)

theorem verdict_retains {n : Nat} {rows : System} {b : Bool}
    (old : Contract.verdict n rows = some b) : verdict n rows = some b := by
  cases hit : PairMasks.verdict rows with
  | none =>
    have win : Contract.fallback n rows = some b := by simpa [Contract.verdict,hit] using old
    simpa [verdict,hit] using fallback_retains win
  | some c => simpa [verdict,Contract.verdict,hit] using old

theorem solve_exact {q : Input} {b : Bool} (hit : solve q = some b) :
    b = true ↔ BooleanSat q := by
  unfold solve at hit
  split at hit
  · rename_i checked
    have width : Width q.width q.rows := by
      simpa only [checks,Width,List.all_eq_true,beq_iff_eq] using checked
    rw [prepare_exact q width] at hit
    by_cases live : ModThreeDense.decide q = true
    · have yes := ((decide_exact q).mp live).2
      have won : verdict q.width (coordinates q.width (trace q.width q.rows)) = some b := by
        simpa only [ite_eq_left live,Option.elim_some] using hit
      exact (verdict_exact (coordinate_width q.width q.rows) won).trans (boolean_coordinates_exact width yes)
    · exact Contract.solve_exact (by simpa [Contract.solve,checked,prepare_exact q width,live] using hit)
  · simp at hit

theorem solve_retains {q : Input} {b : Bool} (old : Contract.solve q = some b) :
    solve q = some b := by
  by_cases checked : checks q = true
  · cases ready : prepare q with
    | none => simpa [Contract.solve,solve,checked,ready] using old
    | some ps =>
      have won : Contract.verdict q.width (coordinates q.width ps) = some b := by
        simpa [Contract.solve,checked,ready] using old
      simpa [solve,checked,ready] using verdict_retains won
  · simp [Contract.solve,checked] at old

end CanonicalResidual.ModThreeDense.PairMasks.Peel
