import ModThreeMixedDemandRawImage
import ModThreeCoordinateRawLiftNative
import ModThreeMixedDemandFixedImageNative
import ModThreeMixedDemandFunctionNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (Vertex encVertex)
open CoordinateMasks.RawPacking (pack)
open ExclusiveChoice (Scope)
open DemandFixedImage (label label_poly)

set_option maxHeartbeats 3850000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encElem
private abbrev R := encRow
private abbrev C := encCNF
private abbrev S := encSystem
private abbrev V := encList N
private abbrev Edge := encPair encVertex encVertex
private abbrev Pack := encPair U (encPair V E)

theorem bound_poly : ComputableInPolyTime bound C U := by
  let size := unary_add' (length_list BatchBinary.encRow) (const 3)
  exact unary_mul' size size

theorem pack_poly : ComputableInPolyTime (fun p : Nat × Scope × F => pack p.1 p.2.1 p.2.2) Pack R := by
  let names := (fst Pack U).snd'.fst'
  let index := unary_to_binary.comp (snd Pack U)
  let coefficient := (contains names index).ite (const (encOut := E) 1) (const (encOut := E) 0)
  let word := mapWithInput (f := fun (p : Nat × Scope × F) j => if p.2.1.contains j then 1 else 0)
    (unary_range' (fst U (encPair V E))) coefficient
  exact encRow_mk_polyTime word (snd U (encPair V E)).snd'

theorem endpoints_poly : ComputableInPolyTime endpoints Edge V := by
  let a := label_poly.comp (fst encVertex encVertex)
  let b := label_poly.comp (snd encVertex encVertex)
  have low : ComputableInPolyTime (fun p : Vertex × Vertex => min (label p.1) (label p.2)) Edge N :=
    ((binary_le' a b).ite a b).of_enc_eq (fun p => by
      by_cases h : label p.1 ≤ label p.2
      · simp [h]
      · simp [h,Nat.min_eq_right (Nat.le_of_not_ge h)])
  have high : ComputableInPolyTime (fun p : Vertex × Vertex => max (label p.1) (label p.2)) Edge N :=
    ((binary_le' a b).ite b a).of_enc_eq (fun p => by
      by_cases h : label p.1 ≤ label p.2
      · simp [h]
      · simp [h,Nat.max_eq_left (Nat.le_of_not_ge h)])
  exact cons' low (cons' high (const []))

theorem guardReadings_poly : ComputableInPolyTime guardReadings C S :=
  mapWithInput (f := fun (f : CNF Nat) e => pack (bound f) (endpoints e) 0) DemandFixedImage.edges_poly
    (pack_poly.comp ((bound_poly.comp (fst C Edge)).prod ((endpoints_poly.comp (snd C Edge)).prod (const 0))))

theorem demandReadings_poly : ComputableInPolyTime demandReadings C S :=
  mapWithInput (f := fun (f : CNF Nat) xs => pack (bound f) xs 1) DemandFixedImage.demands_poly
    (pack_poly.comp ((bound_poly.comp (fst C V)).prod ((snd C V).prod (const 1))))

theorem readings_poly : ComputableInPolyTime readings C S := listAppend' guardReadings_poly demandReadings_poly

theorem raw_poly : ComputableInPolyTime raw C encProblem :=
  (CoordinateMasks.RawLift.input_poly.comp (bound_poly.prod readings_poly)).prod (const (encOut := C) [])

theorem reduceRaw_poly : ComputableInPolyTime reduceRaw C encProblem :=
  raw_poly.comp SupportBlindReduction.reduceThreeSAT_poly

theorem reduceRaw_normalize_poly : ComputableInPolyTime (fun f : CNF Nat =>
    (Signatures.prepare (reduceRaw f).1).map (CoordinateMasks.coordinates (reduceRaw f).1.width)) C (encOption S) :=
  (CoordinateMasks.RawLift.normalize_poly.comp (bound_poly.prod readings_poly)).comp
    SupportBlindReduction.reduceThreeSAT_poly

theorem raw_reduction : PolyTimeReducible C encProblem ThreeSAT {q | Sat q} :=
  ⟨reduceRaw,reduceRaw_poly,fun f => (reduceRaw_exact f).symm⟩

theorem P_eq_NP_of_raw_image_solver (ask : Problem → Bool) (time : ComputableInPolyTime ask encProblem B)
    (correct : ∀ f,ask (reduceRaw f) = true ↔ Sat (reduceRaw f)) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceRaw) (time.comp reduceRaw_poly)
    (fun f => (correct f).trans (reduceRaw_exact f)) enc

theorem P_eq_NP_of_total_on_raw_image
    (total : ∀ f : CNF Nat,∃ b, DemandFunction.solve (reduceRaw f) = some b) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc := by
  have yes : ComputableInPolyTime (fun result : Option Bool => result.getD false) (encOption B) B :=
    .of_finite _
  apply P_eq_NP_of_raw_image_solver _ (yes.comp DemandFunction.solve_poly) _ enc
  intro f
  obtain ⟨b,hit⟩ := total f
  change (DemandFunction.solve (reduceRaw f)).getD false = true ↔ Sat (reduceRaw f)
  rw [hit,Option.getD_some]
  exact DemandFunction.solve_exact hit

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage
