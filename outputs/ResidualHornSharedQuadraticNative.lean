import ResidualHornSharedQuadratic

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open SharedClosure (Blocks encBlocks eligible Trace)
open SharedJoinHardness (Frames Joint encFrames summarize)

set_option maxHeartbeats 2200000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev P := encFrames
private abbrev O := encOption B

theorem single_poly : ComputableInPolyTime single N N := binary_mul' (const 2) id'

theorem product_poly : ComputableInPolyTime (fun p : Nat × Nat => product p.1 p.2) (encPair N N) N := by
  let x := fst N N
  let y := snd N N
  let odd := binary_add' (binary_mul' (const (encOut := N) 2) id') (const 1)
  exact ((beq x y).ite (single_poly.comp x)
    ((binary_le' x y).ite (odd.comp (binary_pair' x y)) (odd.comp (binary_pair' y x)))).of_enc_eq
      (fun p => by simp [product])

theorem coordinateNames_poly : ComputableInPolyTime coordinateNames P K :=
  (AutarkyProfile.dedup_poly N).comp (listAppend' (SAT.computableInPolyTime_vars.comp (fst C G))
    (AffineRows.labels_poly.comp (snd C G)))

private theorem linearRow_poly : ComputableInPolyTime linearRow E E := by
  let e := id' (encIn := E)
  exact encAffineEquation_mk_polyTime N ((map single_poly).comp (encAffineEquation_vars_polyTime N e))
    (encAffineEquation_rhs_polyTime N e)

private theorem bitTerm_poly :
    ComputableInPolyTime (fun p : Bool × Nat => bitTerm p.1 p.2) (encPair B N) K :=
  (fst B N).ite (cons' (single_poly.comp (snd B N)) (const [])) (const [])

private theorem multiple_poly :
    ComputableInPolyTime (fun p : Nat × Eqn => multiple p.1 p.2) (encPair N E) E := by
  let ctx := fst (encPair N E) N
  let eqn := snd N E
  let xs := encAffineEquation_vars_polyTime N eqn
  let rhs := encAffineEquation_rhs_polyTime N eqn
  let cross := mapWithInput (f := fun (p : Nat × Eqn) u => product p.1 u) xs
    (product_poly.comp (ctx.fst'.prod (snd (encPair N E) N)))
  exact encAffineEquation_mk_polyTime N
    (listAppend' cross (bitTerm_poly.comp (rhs.prod (fst N E)))) (const false)

private theorem binaryRow_poly :
    ComputableInPolyTime (fun p : Literal Nat × Literal Nat => binaryRow p.1 p.2) (encPair L L) E := by
  let l := fst L L
  let k := snd L L
  let row := cons' (product_poly.comp (l.fst'.prod k.fst'))
    (listAppend' (bitTerm_poly.comp (l.snd'.prod k.fst')) (bitTerm_poly.comp (k.snd'.prod l.fst')))
  exact encAffineEquation_mk_polyTime N row (bool_and' l.snd' k.snd')

private theorem clauseRow_poly : ComputableInPolyTime clauseRow R E := by
  let source := id' (encIn := R)
  let first := listGetDWithInput source (const 0) (0,false)
  let second := listGetDWithInput source (const 1) (0,false)
  let pins := encAffineEquation_mk_polyTime N
    (cons' (single_poly.comp first.fst') (const [])) first.snd'
  let pair := binaryRow_poly.comp (first.prod second)
  let one := beq (length_list L) (const (encOut := U) 1)
  exact ((listIsEmpty (encA := L)).ite (const (⟨[],true⟩ : Eqn)) (one.ite pins pair)).of_enc_eq
    (fun r => by rcases r with _ | ⟨l, _ | ⟨k,rest⟩⟩ <;> simp [clauseRow])

theorem lift_poly : ComputableInPolyTime lift P G := by
  let extra := encPair P N
  let env := fst extra E
  let times := (multiple_poly.comp (env.snd'.prod (snd extra E)))
  let localRows := mapWithInput (f := fun (p : Frames × Nat) e => multiple p.2 e) (fst P N).snd' times
  let products := flatMapWithInput (f := fun (p : Frames) v => p.2.map (multiple v)) coordinateNames_poly localRows
  let linear := (map linearRow_poly).comp (snd C G)
  let ordinary := (map clauseRow_poly).comp (fst C G)
  exact listAppend' (listAppend' linear ordinary) products

theorem binaryCheck_poly : ComputableInPolyTime binaryCheck R B :=
  unary_le' (length_list L) (const 2)

theorem refute_poly : ComputableInPolyTime refute P O := by
  let guard := allWithInput (test := fun (_ : Frames) r => binaryCheck r) (fst C G)
    (binaryCheck_poly.comp (snd P R))
  exact guard.ite ((XORSAT.computableInPolyTime_solve.comp lift_poly).ite (const none) (const (some false)))
    (const none)

def run (bs : Blocks) : Option Bool :=
  match SharedAffine.run 1 bs with
  | some b => some b
  | none => if bs.all (eligible 1) then refute (summarize bs) else none

theorem summary_sound {bs : Blocks} (shape : ∀ b ∈ bs,eligible 1 b = true)
    (model : ∃ a, SharedClosure.boardModel bs a) : Joint (summarize bs) := by
  obtain ⟨a,ha⟩ := model
  have fits (b : Mixed) (hb : b ∈ bs) : Trace b (SharedClosure.shared bs) a := ⟨a,ha b hb,fun _ _ => rfl⟩
  refine ⟨a,(SharedBinary.frame_eval ..).mpr (fun b hb => SharedBinary.envelope_contains_trace (shape b hb)
    (fits b hb)),(SharedAffine.frame_exact ..).mpr (fun b hb => ?_)⟩
  exact (SharedAffine.hull_exact (p := (b,SharedClosure.shared bs)) (shape b hb)
    (SharedAffine.shared_nodup bs)).1 a (fits b hb)

theorem refute_only {p : Frames} {b : Bool} (hit : refute p = some b) : b = false := by
  unfold refute at hit
  split at hit <;> simp_all

theorem run_exact {bs : Blocks} {b : Bool} (hit : run bs = some b) :
    b = true ↔ ∃ a,SharedClosure.boardModel bs a := by
  cases before : SharedAffine.run 1 bs with
  | some v =>
    have val : v = b := by simpa [run,before] using hit
    subst b
    exact SharedAffine.run_exact before
  | none =>
    by_cases allowed : bs.all (eligible 1) = true
    · have found : refute (summarize bs) = some b := by simpa [run,before,allowed] using hit
      have val := refute_only found
      subst b
      simp only [Bool.false_eq_true,false_iff]
      intro model
      exact Bool.false_ne_true ((refute_exact found).mpr (summary_sound (List.all_eq_true.mp allowed) model))
    · simp [run,before,allowed] at hit

theorem run_extends {bs : Blocks} {b : Bool} (hit : SharedAffine.run 1 bs = some b) : run bs = some b := by
  simp [run,hit]

theorem run_poly : ComputableInPolyTime run encBlocks O := by
  let first := SharedAffine.run_poly 1
  let shaped := allWithInput (test := fun (_ : Blocks) b => eligible 1 b) (id' (encIn := encBlocks))
    ((SharedClosure.eligible_poly 1).comp (snd encBlocks (encPair G C)))
  let fallback := shaped.ite (refute_poly.comp SharedJoinHardness.summarize_poly) (const none)
  exact ((optionIsSome first).ite first fallback).of_enc_eq (fun bs => by
    cases h : SharedAffine.run 1 bs <;> simp [run,h])

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic
