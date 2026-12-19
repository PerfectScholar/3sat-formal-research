import AffineConditionalSyndromeRank

/-! Bit-time certificates for transposing the remaining columns and advancing one table. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (encEqn encSystem)

private abbrev U := encUnary
private abbrev N := encNat
private abbrev T := encBool
abbrev encOptions := encList encBits
abbrev encBlocks := encList encOptions
private abbrev W := encBits
private abbrev S := encOptions
private abbrev B := encBlocks

private theorem columns_poly : ComputableInPolyTime
    (fun q : Options × Nat => activeColumns q.1 q.2) (encPair S U) (encList N) := by
  let P := encPair W U
  let args := fst (encPair S U) P
  let column := snd (encPair S U) P
  let keep := bitsGetDWithInput column.fst' args.snd' false
  let tagged := (zipIdx W).comp (fst S U)
  let chosen := filterWithInput (test := fun (a : Options × Nat) p => p.1.getD a.2 false) tagged keep
  exact (map (unary_to_binary.comp (snd W U))).comp chosen

theorem spanSystem_poly : ComputableInPolyTime
    (fun q : Options × Bits => spanSystem q.1 q.2) (encPair S W) encSystem := by
  let P := encPair T U
  let args := fst (encPair S W) P
  let bit := snd (encPair S W) P
  let tagged := (zipIdx T).comp (bitsToList.comp (snd S W))
  let names := columns_poly.comp (args.fst'.prod bit.snd')
  exact mapWithInput (f := fun (q : Options × Bits) (p : Bool × Nat) =>
    (⟨activeColumns q.1 p.2,p.1⟩ : AffineEquation Nat))
    tagged (encAffineEquation_mk_polyTime N names bit.fst')

theorem inSpan_poly : ComputableInPolyTime (fun q : Options × Bits => inSpan q.1 q.2)
    (encPair S W) T := XORSAT.computableInPolyTime_solve.comp spanSystem_poly

theorem twoXor_poly : ComputableInPolyTime
    (fun q : Nat × Bits × Bits => listXor q.1 [q.2.1,q.2.2])
    (encPair U (encPair W W)) W := by
  let pair := snd U (encPair W W)
  exact bitsXorWithInput (fst U (encPair W W))
    (cons' pair.fst' (cons' pair.snd' (const ([] : Options))))

private abbrev Triple := encPair U (encPair S S)

private theorem combine_poly : ComputableInPolyTime
    (fun q : Nat × Options × Options => combine q.1 q.2.1 q.2.2) Triple S := by
  let base := fst Triple W
  let localV := snd Triple W
  let arg := fst (encPair Triple W) W
  let old := snd (encPair Triple W) W
  let word := twoXor_poly.comp (arg.fst'.fst'.prod (old.prod arg.snd'))
  have row := mapWithInput (f := fun (q : (Nat × Options × Options) × Bits) w =>
    listXor q.1.1 [w,q.2]) base.snd'.fst' word
  exact flatMapWithInput (f := fun (q : Nat × Options × Options) v =>
    q.2.1.map (fun w => listXor q.1 [w,v])) (snd U (encPair S S)).snd' row

abbrev StepInput := Bits × Options × Options × Blocks
abbrev encStepInput := encPair W (encPair S (encPair S B))

theorem advance_poly : ComputableInPolyTime
    (fun q : StepInput => advance q.1 q.2.1 q.2.2.1 q.2.2.2) encStepInput S := by
  let t := fst W (encPair S (encPair S B))
  let data := snd W (encPair S (encPair S B))
  let width := (length_bits.comp t)
  let raw := combine_poly.comp (width.prod (data.fst'.prod data.snd'.fst'))
  let distinct := eraseDupsByWithInput (r := fun (_ : StepInput) x y => decide (x = y)) raw
    (decide_eq' (fst (encPair encStepInput W) W).snd' (snd (encPair encStepInput W) W))
  let env := fst encStepInput W
  let candidate := snd encStepInput W
  let needed := twoXor_poly.comp (((length_bits.comp t).comp env).prod (candidate.prod (t.comp env)))
  let remaining := (flatten W).comp (data.snd'.snd'.comp env)
  let check := inSpan_poly.comp (remaining.prod needed)
  exact filterWithInput (test := fun (q : StepInput) w =>
    inSpan q.2.2.2.flatten (listXor q.1.length [w,q.1])) distinct check

theorem limit_poly : ComputableInPolyTime
    (fun q : Nat × StepInput => limit q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (encPair U encStepInput) (encOption S) := by
  let raw := advance_poly.comp (snd U encStepInput)
  let size := (length_list W).comp raw
  let fit := unary_le' size (fst U encStepInput)
  apply (fit.ite ((optionSome S).comp raw) (const none)).of_enc_eq
  intro q
  simp only [limit,Function.comp_apply,decide_eq_true_eq]

end BooleanWitnessAlgebra.Conditional.Syndrome
