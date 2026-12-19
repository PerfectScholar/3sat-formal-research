import AffineConditionalSyndromeBasisComponents

namespace BooleanWitnessAlgebra.Conditional.Syndrome.BasisComponents

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev W := encBits
private abbrev U := encUnary
private abbrev S := encOptions
private abbrev BS := encBlocks
private abbrev I := encInstance
private abbrev O := encOption B

theorem withoutDirection_poly : ComputableInPolyTime (fun p : Options × Nat => withoutDirection p.1 p.2)
    (encPair S U) S := by
  let Q := encPair S U
  let P := encPair W U
  let outer := fst Q P
  let item := snd Q P
  let serial := (zipIdx W).comp (fst S U)
  let hit := beq item.snd' outer.snd'
  have step := hit.ite (const (encOut := W) []) item.fst'
  have prog := mapWithInput (f := fun (p : Options × Nat) (v : Bits × Nat) =>
    if v.2 == p.2 then [] else v.1) serial step
  apply prog.of_enc_eq
  intro p
  apply congrArg S
  apply List.ext_getElem (by simp [withoutDirection])
  intro j hp hq
  simp [withoutDirection,List.getElem_zipIdx]

attribute [local irreducible] withoutDirection in
theorem coordinates_poly : ComputableInPolyTime (fun p : Options × Bits => coordinates p.1 p.2)
    (encPair S W) W := by
  let Q := encPair S W
  let args := fst Q U
  let indices := range.comp ((length_list W).comp (fst S W))
  let image := withoutDirection_poly.comp (args.fst'.prod (snd Q U))
  let qualifies := inSpan_poly.comp (image.prod args.snd')
  exact listToBits.comp (mapWithInput
    (f := fun (p : Options × Bits) i => !inSpan (withoutDirection p.1 i) p.2) indices (bool_not.comp qualifies))

theorem normalize_poly : ComputableInPolyTime normalize I I := by
  let target := fst W BS
  let rows := snd W BS
  let width := length_bits.comp target
  let anchor : ComputableInPolyTime DensePair.anchor S W := headD (encA := W) []
  let delta := bitsXorWithInput width (cons' target ((map anchor).comp rows))
  exact delta.prod (FiberMass.normalized_poly.comp (width.prod rows))

theorem basis_poly : ComputableInPolyTime basis I S :=
  DensePair.hull_poly.comp ((flatten W).comp (snd W BS))

attribute [local irreducible] coordinates in
private theorem translate_poly : ComputableInPolyTime (fun p : Options × Blocks => translate p.1 p.2)
    (encPair S BS) BS := by
  let Q := encPair S BS
  let A := encPair Q S
  let args := fst A W
  let v := snd A W
  have bits : ComputableInPolyTime (fun p : ((Options × Blocks) × Options) × Bits =>
      coordinates p.1.1.1 p.2) (encPair A W) W :=
    coordinates_poly.comp (args.fst'.fst'.prod v)
  have options := mapWithInput (f := fun (p : (Options × Blocks) × Options) x => coordinates p.1.1 x)
    (snd Q S) bits
  exact mapWithInput (f := fun (p : Options × Blocks) v => v.map (coordinates p.1))
    (snd S BS) options

attribute [local irreducible] translate in
theorem transform_poly : ComputableInPolyTime (fun p : Instance × Options => transform p.1 p.2)
    (encPair I S) I := by
  let q := fst I S
  let bs := snd I S
  exact (coordinates_poly.comp (bs.prod q.fst')).prod (translate_poly.comp (bs.prod q.snd'))

attribute [local irreducible] normalize basis transform in
theorem attempt_poly : ComputableInPolyTime attempt I O := by
  let vecs := basis_poly.comp normalize_poly
  have tests : ComputableInPolyTime (fun q => inSpan (basis (normalize q)) (normalize q).1) I B :=
    inSpan_poly.comp (vecs.prod normalize_poly.fst')
  have solve : ComputableInPolyTime
      (fun q => CoordinateComponents.attempt (transform (normalize q) (basis (normalize q)))) I O :=
    CoordinateComponents.attempt_poly.comp (transform_poly.comp (normalize_poly.prod vecs))
  exact tests.ite solve (const (some false))

def solve (q : Instance) : Option Bool :=
  (attempt q).orElse (fun _ => CoordinateComponents.solve q)

theorem solve_sound {q : Instance} {v : Bool} (found : solve q = some v) : v = true ↔ RePair.HasSum q := by
  cases h : attempt q with
  | none => exact CoordinateComponents.solve_sound (by simpa [solve,h] using found)
  | some _ => exact attempt_sound (by simpa [solve,h] using found)

theorem solve_retains {q : Instance} {v : Bool} (prior : CoordinateComponents.solve q = some v) :
    solve q = some v := by
  cases got : attempt q with
  | none => simp [solve,got,prior]
  | some b =>
    have same : b = v := Bool.eq_iff_iff.mpr
      ((attempt_sound got).trans ((CoordinateComponents.solve_sound prior).symm))
    simp [solve,got,same]

attribute [local irreducible] attempt in
theorem solve_poly : ComputableInPolyTime solve I O := by
  let prog := optionElimWithInput (body := fun (_ : Instance) (v : Bool) => some v)
    attempt_poly CoordinateComponents.solve_poly ((optionSome B).comp (snd I B))
  exact prog.of_enc_eq (fun q => by unfold solve; cases attempt q <;> rfl)

end BooleanWitnessAlgebra.Conditional.Syndrome.BasisComponents

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.BasisSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev O := encOption B

def attempt (ms : Menus) : Option Bool := BasisComponents.solve (Closure.closed ms)

theorem attempt_sound {ms : Menus} (nd : (allEdges ms).Nodup) {b : Bool}
    (got : attempt ms = some b) : b = true ↔ ∃ bits p, Fits (select ms bits) p :=
  (BasisComponents.solve_sound got).trans (Closure.closed_exact nd)

theorem attempt_retains {ms : Menus} {v : Bool} (prior : Closure.Split.attempt ms = some v) :
    attempt ms = some v := BasisComponents.solve_retains prior

theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  BasisComponents.solve_poly.comp Closure.closed_poly

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact (attempt_sound nd out).trans ((exists_congr fun bits => (learn_none nd bits).symm).trans
    (learnThreeSAT_exact f))

attribute [local irreducible] attempt menusFor in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF encCNF O := by
  unfold attemptCNF
  exact attempt_poly.comp menusFor_poly

theorem P_eq_NP_if_total (total : ∀ f, ∃ b, attemptCNF f = some b)
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding = NP encoding := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (attemptCNF f).getD false)
    (optionGetDWithInput attemptCNF_poly (const false)) _ encoding
  intro f
  obtain ⟨v,hv⟩ := total f
  simpa only [hv,Option.getD_some] using attemptCNF_sound hv

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.BasisSplit

