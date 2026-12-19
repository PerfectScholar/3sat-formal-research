import ModThreePairMasksPlanePivotNative
import ModThreePairMasksParallelPivotSolve
import ModThreePairMasksRelativeSweepNative

namespace CanonicalResidual.ModThreeDense.PairMasks.PlanePivot

open Turing.MultiTapeTM Cslib.Complexity ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev S := encSystem
private abbrev Q := encPair U S
private abbrev K := encPair Q U
private abbrev O := encOption B

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

def finish (n : Nat) (rows : System) : Option Bool :=
  (Bucket.Relative.finish n rows).orElse fun _ => ParallelPivot.finish (Peel.trim n rows)

def solve (n : Nat) (rows : System) : Option Bool :=
  ((choose n rows).bind (plan rows)).bind (finish n)

theorem finish_exact {n : Nat} {rows : System} {b : Bool} (size : Width n rows)
    (hit : finish n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  cases old : Bucket.Relative.finish n rows with
  | none =>
    have dims : Width n (Peel.trim n rows) := fun r hr => size r ((Peel.trim_sublist n rows).subset hr)
    exact (ParallelPivot.finish_exact dims (by simpa [finish,old] using hit)).trans (Peel.trim_exact size)
  | some _ => exact Bucket.Relative.finish_exact size (by simpa [finish,old] using hit)

theorem solve_exact {n : Nat} {rows : System} {b : Bool} (size : Width n rows)
    (hit : solve n rows = some b) : b = true ↔ Peel.Accepts n rows := by
  obtain ⟨out,proj,yes⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨j,_,step⟩ := Option.bind_eq_some_iff.mp proj
  exact (finish_exact (plan_width size step) yes).trans (plan_exact size step)

theorem finish_poly : ComputableInPolyTime (fun p : Nat × System => finish p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    Bucket.Relative.finish_poly (ParallelPivot.finish_poly.comp Peel.trim_poly) ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases e : Bucket.Relative.finish p.1 p.2 <;> simp [finish,e])

theorem solve_poly : ComputableInPolyTime (fun p : Nat × System => solve p.1 p.2) Q O := by
  let found := plan_poly.comp ((fst Q U).snd'.prod (snd Q U))
  let checked := finish_poly.comp ((fst K S).fst'.fst'.prod (snd K S))
  let run := optionElimWithInput (body := fun (p : (Nat × System) × Nat) out => finish p.1.1 out)
    found (const none) checked
  let outer := optionElimWithInput (body := fun (p : Nat × System) j => (plan p.2 j).elim none (finish p.1))
    choose_poly (const none) run
  exact outer.of_enc_eq (fun p => by
    cases e : choose p.1 p.2 with
    | none => simp [solve,e]
    | some j => cases h : plan p.2 j <;> simp [solve,e,h])

end CanonicalResidual.ModThreeDense.PairMasks.PlanePivot
