import AffineConditionalSyndromeQuotient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SpanQuotient

open Cslib Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev W := encBits
private abbrev S := encOptions
private abbrev B := encBlocks
private abbrev P := encPair U W
abbrev encProgram := encList P
private abbrev G := encProgram
private abbrev M := encPair S G
private abbrev Input := Nat × Options
private abbrev I := encPair U S
private abbrev Step := (Nat × Scan) × Nat
private abbrev E := encPair (encPair U M) U

private theorem resize_poly : ComputableInPolyTime (fun q : Nat × Bits => resize q.1 q.2)
    (encPair U W) W :=
  twoXor_poly.comp ((fst U W).prod ((snd U W).prod (const [])))

theorem cancel_poly : ComputableInPolyTime (fun q : Nat × Bits × Bits => cancel q.1 q.2.1 q.2.2)
    (encPair U (encPair W W)) W := by
  let i := fst U (encPair W W)
  let p := (snd U (encPair W W)).fst'
  let v := (snd U (encPair W W)).snd'
  let set := bitsGetDWithInput v i false
  exact set.ite (twoXor_poly.comp ((length_bits.comp v).prod (v.prod p))) v

attribute [local irreducible] resize cancel

set_option maxHeartbeats 950000 in
private theorem scanStep_poly :
    ComputableInPolyTime (fun q : Step => scanStep q.1.1 q.1.2 q.2) E M := by
  let i := snd (encPair U M) U
  let s := (fst (encPair U M) U).snd'
  let q := fst E W
  let picked := snd E W
  let w := resize_poly.comp (q.fst'.fst'.prod picked)
  let pivot := findWithInput (test := fun (a : Step) v => v.getD a.2 false) s.fst'
    (bitsGetDWithInput picked q.snd' false)
  let source := (fst (encPair E W) W).fst'
  let row := snd (encPair E W) W
  let updated := mapWithInput (f := fun (a : Step × Bits) r => cancel a.1.2 (resize a.1.1.1 a.2) r)
    (s.fst'.comp q) (cancel_poly.comp (source.snd'.prod ((w.comp (fst (encPair E W) W)).prod row)))
  let log := s.snd'.comp q
  let next := listAppend' log (cons' (q.snd'.prod w) (const []))
  apply (optionElimWithInput (body := fun (a : Step) p =>
    (a.1.2.1.map (cancel a.2 (resize a.1.1 p)), a.1.2.2 ++ [(a.2, resize a.1.1 p)]))
    pivot s (updated.prod next)).of_enc_eq
  intro a
  unfold scanStep
  cases a.1.2.1.find? (fun v => v.getD a.2 false) <;> rfl

private theorem map_cancel_size (i : Nat) (p : Bits) (rows : Options) :
    (S (rows.map (cancel i p))).length = (S rows).length := by
  induction rows with
  | nil => rfl
  | cons v tail ih =>
    have grow (x : Bits) (xs : Options) :
        (S (x :: xs)).length = 2 * x.length + 1 + (S xs).length := by
      simp only [S, encOptions, encList_cons, List.length_append, length_frame, encBits_apply]
    rw [List.map_cons, grow, grow, cancel_length, ih]

private theorem scan_growth (m i : Nat) (s : Scan) (small : i < m) :
    (M (scanStep m s i)).length ≤ (M s).length + 6 * (m + 1) := by
  unfold scanStep
  split
  · exact Nat.le_add_right _ _
  · rename_i p _
    change (M (s.1.map (cancel i (resize m p)), s.2 ++ [(i, resize m p)])).length ≤ _
    have addOne : (G (s.2 ++ [(i, resize m p)])).length = (G s.2).length + (4 * i + 2 * m + 3) := by
      simp only [G, encProgram, encList_append, List.length_append, encList_cons, encList_nil,
        List.append_nil, length_frame, length_encPair, encBits_apply, encUnary_apply,
        List.length_replicate, resize_length]
      omega
    simp only [M, length_encPair, map_cancel_size, addOne]
    omega

attribute [local irreducible] scanStep

set_option maxHeartbeats 1200000 in
theorem build_poly : ComputableInPolyTime (fun q : Input => build q.1 q.2) I G := by
  unfold build
  let w := fst U S
  let cs := snd U S
  let width := w.comp (fst I W)
  let start := (mapWithInput (f := fun (q : Input) v => resize q.1 v) cs
    (resize_poly.comp (width.prod (snd I W)))).prod (const (encOut := G) [])
  let coords := range.comp w
  let args := fst (encPair I M) U
  let step := scanStep_poly.comp ((args.fst'.fst'.prod args.snd').prod (snd (encPair I M) U))
  have growth (q : Input) (state : Scan) (i : Nat) (used : i ∈ List.range q.1) :
      (M (scanStep q.1 state i)).length ≤ (M state).length + 6 * ((I q).length + 1) := by
    have widthLE : q.1 ≤ (I q).length := by
      simpa only [encUnary_apply, List.length_replicate] using length_le_encPair_left U S q
    exact (scan_growth q.1 i state (List.mem_range.mp used)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right widthLE 1)) _)
  let bound : PolyBounded (fun q : Input => (I q).length) (fun q => 6 * ((I q).length + 1)) :=
    (PolyBounded.const 6).mul (PolyBounded.self.add (.const 1))
  exact (foldlWithInput_of_bounded_growth
    (list := fun q : Input => List.range q.1) (step := fun q => scanStep q.1)
    start ⟨coords, step, inferInstance, inferInstance⟩ ⟨bound, growth⟩).snd'

private abbrev Run := Nat × Program × Bits
private abbrev R := encPair U (encPair G W)

theorem apply_poly :
    ComputableInPolyTime (fun q : Run => applyProgram q.1 q.2.1 q.2.2) R W := by
  unfold applyProgram
  let data := snd U (encPair G W)
  let start := resize_poly.comp ((fst U (encPair G W)).prod data.snd')
  let pivot := snd W P
  let step : ComputableInPolyTime (fun q : Bits × Pivot => cancel q.2.1 q.2.2 q.1)
      (encPair W P) W := cancel_poly.comp (pivot.fst'.prod (pivot.snd'.prod (fst W P)))
  exact foldl_of_bounded_growth (encA := P) (encL := G)
    (step := fun w p => cancel p.1 p.2 w) data.fst' start step
    (growth := 0) (fun v p => by simp only [encBits_apply, cancel_length, Nat.add_zero, le_refl])

private abbrev Context := Nat × Program
private abbrev C := encPair U G

attribute [local irreducible] build applyProgram

theorem projectBlock_poly :
    ComputableInPolyTime (fun q : Context × Options => projectBlock q.1.1 q.1.2 q.2) (encPair C S) S := by
  let q := fst (encPair C S) W
  let v := snd (encPair C S) W
  let rewrite := apply_poly.comp (q.fst'.fst'.prod (q.fst'.snd'.prod v))
  let raw := mapWithInput (f := fun (p : Context × Options) w => applyProgram p.1.1 p.1.2 w)
    (snd C S) rewrite
  exact eraseDupsByWithInput (r := fun (_ : Context × Options) x y => decide (x = y)) raw
    (decide_eq' (fst (encPair (encPair C S) W) W).snd' (snd (encPair (encPair C S) W) W))

attribute [local irreducible] projectBlock

theorem projectBlocks_poly :
    ComputableInPolyTime (fun q : Context × Blocks => projectBlocks q.1.1 q.1.2 q.2) (encPair C B) B := by
  let q := fst (encPair C B) S
  let row := snd (encPair C B) S
  exact mapWithInput (f := fun (p : Context × Blocks) b => projectBlock p.1.1 p.1.2 b)
    (snd C B) (projectBlock_poly.comp (q.fst'.prod row))

private abbrev A := DensePair.encBlockPair
private abbrev L := DensePair.encPairs
private abbrev Split := Nat × List DensePair.Pair
private abbrev F := encPair U L
abbrev encMixed := encPair W (encPair L B)

attribute [local irreducible] DensePair.dense DensePair.summarize

set_option maxHeartbeats 600000 in
private theorem selected_poly : ComputableInPolyTime (fun q : Split => selected q.1 q.2) F L := by
  let args := fst F A
  let pair := snd F A
  exact filterWithInput (test := fun (q : Split) p => DensePair.dense q.1 p)
    (snd U L) (DensePair.dense_poly.comp (args.fst'.prod pair))

private theorem unpack_poly : ComputableInPolyTime DensePair.unpack L B := by
  let p := snd L A
  exact flatMapWithInput (f := fun (_ : List DensePair.Pair) x => [x.1, x.2])
    id' (cons' p.fst' (cons' p.snd' (const [])))

private theorem residual_poly : ComputableInPolyTime
    (fun q : Nat × List DensePair.Pair × Blocks => residual q.1 q.2.1 q.2.2)
    (encPair U (encPair L B)) B := by
  let input := encPair U (encPair L B)
  let args := fst input A
  let pair := snd input A
  let isDense := DensePair.dense_poly.comp (args.fst'.prod pair)
  let remain := filterWithInput (test := fun (q : Nat × List DensePair.Pair × Blocks) p =>
    !DensePair.dense q.1 p) (snd U (encPair L B)).fst' (bool_not.comp isDense)
  exact listAppend' (unpack_poly.comp remain) (snd U (encPair L B)).snd'

private theorem columns_poly : ComputableInPolyTime (fun q : Split => DensePair.columns q.1 q.2) F S := by
  let args := fst F A
  let x := snd F A
  let one := DensePair.summarize_poly.comp (args.fst'.prod x)
  exact flatMapWithInput (f := fun (q : Split) p => (DensePair.summarize q.1 p).2) (snd U L) one.snd'

private theorem shifts_poly : ComputableInPolyTime (fun q : Split => DensePair.shifts q.1 q.2) F S := by
  let args := fst F A
  let x := snd F A
  let one := DensePair.summarize_poly.comp (args.fst'.prod x)
  exact mapWithInput (f := fun (q : Split) p => (DensePair.summarize q.1 p).1) (snd U L) one.fst'

attribute [local irreducible] selected residual DensePair.columns DensePair.shifts projectBlocks

set_option maxHeartbeats 850000 in
theorem prepare_poly : ComputableInPolyTime prepare encMixed encInstance := by
  let v := fst W (encPair L B)
  let d := snd W (encPair L B)
  let m := length_bits.comp v
  let good := m.prod (selected_poly.comp (m.prod d.fst'))
  let code : ComputableInPolyTime loadProjection encMixed G :=
    build_poly.comp (m.prod (columns_poly.comp good))
  let t := bitsXorWithInput m (cons' v (shifts_poly.comp good))
  let rs := residual_poly.comp (m.prod d)
  let a := apply_poly.comp (m.prod (code.prod t))
  let b := projectBlocks_poly.comp ((m.prod code).prod rs)
  exact a.prod b

attribute [local irreducible] prepare

theorem solve_poly :
    ComputableInPolyTime (fun q : Nat × Mixed => solve q.1 q.2)
      (encPair U encMixed) (encOption encBool) := by
  let d := prepare_poly.comp (snd U encMixed)
  exact run_poly.comp (((fst U encMixed).prod d.fst').prod d.snd')

theorem automatic_poly : ComputableInPolyTime automatic encMixed (encOption encBool) :=
  adaptive_poly.comp prepare_poly

end BooleanWitnessAlgebra.Conditional.Syndrome.SpanQuotient
