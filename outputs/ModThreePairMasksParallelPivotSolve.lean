import ModThreePairMasksParallelPivotNative
import ModThreePairMasksHornFastNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ParallelPivot

open Cslib.Logic.PL Turing.MultiTapeTM Cslib.Complexity ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev S := encSystem
private abbrev Q := encPair U S
private abbrev O := encOption B

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

def finish (rows : System) : Option Bool :=
  (PairMasks.verdict rows).orElse fun _ => Prime.Threshold.fast rows

def solve (n : Nat) (rows : System) : Option Bool :=
  let reduced := trim n rows
  if reduced.length < rows.length then finish reduced else none

theorem finish_exact {n : Nat} {rows : System} {b : Bool} (size : Width n rows)
    (hit : finish rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : PairMasks.verdict rows with
  | none => exact Prime.Threshold.fast_exact size (by simpa [finish,old] using hit)
  | some _ => exact PairMasks.verdict_exact size (by simpa [finish,old] using hit)

theorem solve_exact {n : Nat} {rows : System} {b : Bool} (size : Width n rows)
    (hit : solve n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  unfold solve at hit
  dsimp only at hit
  split at hit
  · exact (finish_exact (iterate_width size rows.length) hit).trans (trim_exact size)
  · simp at hit

theorem finish_poly : ComputableInPolyTime finish S O := by
  let run := optionElimWithInput (body := fun (_ : System) b => some b) PairMasks.verdict_poly
    Prime.Threshold.fast_poly ((optionSome B).comp (snd S B))
  exact run.of_enc_eq (fun rows => by cases h : PairMasks.verdict rows <;> simp [finish,h])

theorem solve_poly : ComputableInPolyTime (fun p : Nat × System => solve p.1 p.2) Q O := by
  let l := length_list encRow
  let out := snd S S
  let ready := unary_lt' (l.comp out) (l.comp (fst S S))
  let run := (ready.ite (finish_poly.comp out) (const none)).comp ((snd U S).prod trim_poly)
  exact run.of_enc_eq (fun p => by simp [solve])

end CanonicalResidual.ModThreeDense.PairMasks.ParallelPivot
