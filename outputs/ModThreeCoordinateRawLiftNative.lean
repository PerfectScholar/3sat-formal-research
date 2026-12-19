import ModThreeCoordinateRawLift
import ModThreeCoordinateMasksNative

namespace CanonicalResidual.ModThreeDense.CoordinateMasks.RawLift

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Signatures (prepare prepare_poly)

set_option maxHeartbeats 2850000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev E := encElem
private abbrev R := encRow
private abbrev S := encSystem
private abbrev W := encWord
private abbrev I := encPair R U

theorem rawRow_poly : ComputableInPolyTime (fun p : Nat × Row × Nat => rawRow p.1 p.2)
    (encPair U I) R := by
  let i := (snd U I).snd'
  let row := (snd U I).fst'
  let left := replicate i (const (encOut := E) 0)
  let count := unary_sub' (unary_sub' (fst U I) i) (const 1)
  let right := replicate count (const (encOut := E) 0)
  have neg : ComputableInPolyTime (Neg.neg : F → F) E E := .of_finite _
  let coefficients := listAppend' left (listAppend' (cons' (const (encOut := E) 1) right)
    ((map neg).comp (rowCoeffs_poly.comp row)))
  have word : ComputableInPolyTime (fun p : Nat × Row × Nat => (rawRow p.1 p.2).coeffs) (encPair U I) W :=
    coefficients.of_enc_eq (fun _ => by simp [Function.comp_def,rawRow,List.cons_append])
  exact encRow_mk_polyTime word (neg.comp (rowRhs_poly.comp row))

theorem rawRows_poly : ComputableInPolyTime rawRows S S := by
  let count := (length_list R).comp (fst S I)
  exact mapWithInput (f := fun (rs : System) p => rawRow rs.length p) (zipIdx R)
    (rawRow_poly.comp (count.prod (snd S I)))

theorem input_poly : ComputableInPolyTime (fun p : Nat × System => input p.1 p.2) (encPair U S) encInput := by
  let rows := snd U S
  let width := unary_add' ((length_list R).comp rows) (fst U S)
  exact encInput_mk_polyTime width (rawRows_poly.comp rows)

theorem prepare_lift_poly :
    ComputableInPolyTime (fun p : Nat × System => prepare (input p.1 p.2)) (encPair U S)
      (encOption Signatures.encTrace) :=
  prepare_poly.comp input_poly

theorem normalize_poly :
    ComputableInPolyTime (fun p : Nat × System =>
      (prepare (input p.1 p.2)).map (coordinates (input p.1 p.2).width))
      (encPair U S) (encOption S) := by
  let q := encPair U S
  let ps := Signatures.encTrace
  let width := encInput_width_polyTime (input_poly.comp (fst q ps))
  exact optionMapWithInput (f := fun (p : Nat × System) t => coordinates (input p.1 p.2).width t)
    prepare_lift_poly (coordinateTable_poly.comp (width.prod (snd q ps)))

end CanonicalResidual.ModThreeDense.CoordinateMasks.RawLift
