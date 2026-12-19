import AffineConditionalSyndromeDensePair

/-! Packed bit time for recognizing the affine sums and absorbing them with one span test. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.DensePair

open Cslib Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev W := encBits
private abbrev S := encOptions
private abbrev T := encBool
abbrev encBlockPair := encPair S S
abbrev encAffineBlock := encPair W S
abbrev encPairs := encList encBlockPair
abbrev Input := Bits × List Pair
abbrev encInput := encPair W encPairs

private theorem extend_poly : ComputableInPolyTime (fun q : Options × Bits => extend q.1 q.2)
    (encPair S W) S :=
  inSpan_poly.ite (fst S W) (cons' (snd S W) (fst S W))

private theorem extend_growth (rows : Options) (v : Bits) :
    (S (extend rows v)).length ≤ (S rows).length + (2 * (W v).length + 1) := by
  unfold extend
  split
  · exact Nat.le_add_right _ _
  · change ((encList W) (v :: rows)).length ≤ ((encList W) rows).length + (2 * (W v).length + 1)
    simp only [encList_cons, List.length_append, length_frame]
    omega

attribute [local irreducible] extend

set_option maxHeartbeats 1000000 in
theorem hull_poly : ComputableInPolyTime hull S S := by
  unfold hull
  have step : ComputableInPolyTime (fun q : (Options × Options) × Bits => extend q.1.2 q.2)
      (encPair (encPair S S) W) S :=
    extend_poly.comp ((fst (encPair S S) W).snd'.prod (snd (encPair S S) W))
  refine foldlWithInput_of_bounded_growth (encA := W) (encL := S) (encB := S)
    (list := id) (step := fun (_ : Options) => extend)
    (growth := fun qs => 2 * (S qs).length + 1) (const [])
    ⟨id', step, inferInstance, inferInstance⟩
    ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1), ?_⟩
  intro qs kept v used
  have hv : (W v).length ≤ (S qs).length := length_le_encList_of_mem W used
  exact (extend_growth kept v).trans (by omega)

private theorem anchor_poly : ComputableInPolyTime anchor S W :=
  headD (encA := W) []

theorem normalize_poly : ComputableInPolyTime (fun q : Nat × Options => normalize q.1 q.2)
    (encPair U S) S := by
  let I := encPair U S
  let q := fst I W
  let v := snd I W
  let delta := twoXor_poly.comp (q.fst'.prod (v.prod (anchor_poly.comp q.snd')))
  let rows := mapWithInput (f := fun (p : Nat × Options) x => listXor p.1 [x, anchor p.2])
    (snd U S) delta
  exact eraseDupsByWithInput (r := fun (_ : Nat × Options) x y => decide (x = y)) rows
    (decide_eq' (fst (encPair I W) W).snd' (snd (encPair I W) W))

attribute [local irreducible] hull anchor normalize

theorem summarize_poly : ComputableInPolyTime (fun q : Nat × Pair => summarize q.1 q.2)
    (encPair U encBlockPair) encAffineBlock := by
  let m := fst U encBlockPair
  let ps := snd U encBlockPair
  let a := anchor_poly.comp ps.fst'
  let b := anchor_poly.comp ps.snd'
  let left := normalize_poly.comp (m.prod ps.fst')
  let right := normalize_poly.comp (m.prod ps.snd')
  exact (twoXor_poly.comp (m.prod (a.prod b))).prod (hull_poly.comp (listAppend' left right))

attribute [local irreducible] summarize

theorem dense_poly : ComputableInPolyTime (fun q : Nat × Pair => dense q.1 q.2)
    (encPair U encBlockPair) T := by
  let m := fst U encBlockPair
  let ps := snd U encBlockPair
  let len := length_list W
  let left := len.comp (normalize_poly.comp (m.prod ps.fst'))
  let right := len.comp (normalize_poly.comp (m.prod ps.snd'))
  let exp := len.comp summarize_poly.snd'
  exact binary_lt' (binary_two_pow.comp exp) (unary_to_binary.comp (unary_add' left right))

attribute [local irreducible] dense

set_option maxHeartbeats 700000 in
theorem accepts_poly : ComputableInPolyTime (fun q : Input => accepts q.1 q.2)
    encInput (encOption T) := by
  let target := fst W encPairs
  let ps := snd W encPairs
  let q := fst encInput encBlockPair
  let p := snd encInput encBlockPair
  let width := length_bits.comp target
  let args := (width.comp q).prod p
  let fits := allWithInput (test := fun (a : Input) v => dense a.1.length v)
    ps (dense_poly.comp args)
  let one := summarize_poly.comp args
  let rawShifts := mapWithInput (f := fun (a : Input) v => (summarize a.1.length v).1) ps one.fst'
  let rawCols := flatMapWithInput (f := fun (a : Input) v => (summarize a.1.length v).2) ps one.snd'
  let goal := bitsXorWithInput width (cons' target rawShifts)
  let solve := (optionSome T).comp (inSpan_poly.comp (rawCols.prod goal))
  exact fits.ite solve (const none)

end BooleanWitnessAlgebra.Conditional.Syndrome.DensePair
