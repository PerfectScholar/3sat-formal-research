import ModThreePairMasksPrimeSolve
import ModThreePairMasksHornFastNative
import ModThreePairMasksRelativeSweepNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CoordinateMasks (coordinateTable_poly coordinates)
open Signatures

private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encElem
private abbrev R := encList (encPair encNat B)
private abbrev C := encCNF
private abbrev S := encSystem
private abbrev Q := encPair U S
private abbrev J := encPair Q U
private abbrev O := encOption B
private abbrev A := GuardImplicationTable.encOracle

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private theorem finish_local_poly : ComputableInPolyTime (fun p : Nat × System => finishLocal p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    Bucket.Relative.finish_trimmed_poly (Threshold.fast_poly.comp (snd U S)) ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : Bucket.Relative.finishTrimmed p.1 p.2 <;> simp [finishLocal,h])

private theorem finish_trimmed_poly : ComputableInPolyTime (fun p : Nat × System => finishTrimmed p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    finish_local_poly ParallelPivot.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : finishLocal p.1 p.2 <;> simp [finishTrimmed,h])

private theorem finish_through_plane_poly :
    ComputableInPolyTime (fun p : Nat × System => finishThroughPlane p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    finish_trimmed_poly PlanePivot.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : finishTrimmed p.1 p.2 <;> simp [finishThroughPlane,h])

theorem finish_poly : ComputableInPolyTime (fun p : Nat × System => finish p.1 p.2) Q O := by
  let after := finish_through_plane_poly.comp ((fst U S).prod Peel.trim_poly)
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    (PairMasks.verdict_poly.comp (snd U S)) after ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : PairMasks.verdict p.2 <;> simp [finish,h])

theorem finish_with_layout_poly :
    ComputableInPolyTime (fun p : Nat × System => finishWithLayout p.1 p.2) Q O := by
  let after := ResidueLayout.solve_poly.comp ((fst U S).prod Peel.trim_poly)
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    finish_poly after ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : finish p.1 p.2 <;> simp [finishWithLayout,h])

theorem finish_with_selection_poly :
    ComputableInPolyTime (fun p : Nat × System => finishWithSelection p.1 p.2) Q O := by
  let after := ResidueLayout.Selection.solve_poly.comp ((fst U S).prod Peel.trim_poly)
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    finish_with_layout_poly after ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : finishWithLayout p.1 p.2 <;> simp [finishWithSelection,h])

theorem fallback_poly : ComputableInPolyTime (fun p : Nat × System => fallback p.1 p.2) Q O := by
  let api := id'.prod (GuardImplicationTable.build_poly.comp (Contract.core_poly.comp (snd U S)))
  let rejected := (snd Q A).fst'
  let residual := finish_with_selection_poly.comp ((fst Q A).fst'.prod Contract.reduce_poly)
  exact (rejected.ite (const (some false)) residual).comp api

theorem verdict_poly : ComputableInPolyTime (fun p : Nat × System => verdict p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    (PairMasks.verdict_poly.comp (snd U S)) fallback_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : PairMasks.verdict p.2 <;> simp [verdict,h])

theorem solve_poly : ComputableInPolyTime solve encInput O := by
  have width : ComputableInPolyTime Input.width encInput U := by fun_prop
  have rows : ComputableInPolyTime Input.rows encInput S := by fun_prop
  let n := width.comp (fst encInput encTrace)
  let forms := coordinateTable_poly.comp (n.prod (snd encInput encTrace))
  let inner := optionElimWithInput (body := fun (q : Input) ps => verdict q.width (coordinates q.width ps))
    prepare_poly (const (some false)) (verdict_poly.comp (n.prod forms))
  have check : ComputableInPolyTime (fun p : Input × Row => p.2.coeffs.length == p.1.width)
      (encPair encInput encRow) B :=
    beq ((length_list E).comp (rowCoeffs_poly.comp (snd encInput encRow))) (width.comp (fst encInput encRow))
  have okay : ComputableInPolyTime checks encInput B :=
    allWithInput (test := fun (q : Input) (r : Row) => r.coeffs.length == q.width) rows check
  exact okay.ite inner (const none)

end CanonicalResidual.ModThreeDense.PairMasks.Prime
