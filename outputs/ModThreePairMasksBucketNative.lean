import ModThreePairMasksBucketSolve
import ModThreePairMasksPeelNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoordinateMasks (activeSupport_poly coordinateTable_poly coordinates)
open CanonicalResidual.PinSummary.ExteriorScope
open Signatures

private abbrev E := encElem
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev S := encSystem
private abbrev Us := encList U
private abbrev Q := encPair U S
private abbrev J := encPair Q U
private abbrev O := encOption B
private abbrev A := GuardImplicationTable.encOracle
private abbrev D := encPair B B
private abbrev Ready := encPair S U
private abbrev TableQuery := encPair Ready Us

set_option maxHeartbeats 2250000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

theorem boundary_poly : ComputableInPolyTime (fun p : (Nat × System) × Nat =>
    boundary p.1.1 p.2 p.1.2) J Us := by
  let args := fst J U
  let i := snd J U
  let has := bne i args.snd'
  let probe := fst (encPair J U) encRow
  let r := snd (encPair J U) encRow
  let read := Peel.reads_poly.comp (r.prod probe.snd')
  let used := anyWithInput (test := fun (p : ((Nat × System) × Nat) × Nat) r => Peel.reads r p.2)
    args.fst'.snd' read
  exact filterWithInput (test := fun (p : (Nat × System) × Nat) i =>
    i != p.2 && p.1.2.any (fun r => Peel.reads r i))
    (unary_range' ((fst Q U).fst')) (bool_and' has used)

private theorem label_poly : ComputableInPolyTime (fun p : List Nat × (Bool × Bool) => label p.1 p.2)
    (encPair Us D) R := by
  let ds := snd Us D
  let bits := cons' ds.fst' (cons' ds.snd' (const []))
  let names := (map unary_to_binary).comp (fst Us D)
  exact ((zip N B).comp (names.prod bits)).of_enc_eq (fun _ => by simp [label])

private theorem reading_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => reading p.1 p.2) (encPair R U) B := by
  let q := encPair R U
  let l := snd q L
  let name := unary_to_binary.comp (fst q L).snd'
  let pick := findWithInput (test := fun (p : Clause Nat × Nat) l => l.1 == p.2)
    (fst R U) (beq l.fst' name)
  let phase := optionMapWithInput (f := fun (_ : Clause Nat × Nat) l => l.2) pick l.snd'
  exact optionGetDWithInput phase (const false)

theorem score_poly :
    ComputableInPolyTime (fun p : Row × Clause Nat => score p.1 p.2) (encPair encRow R) E := by
  let q := encPair encRow R
  let T := encPair E U
  let input := fst q T
  let term := snd q T
  let bitValue : ComputableInPolyTime bit B E := .of_finite _
  let read := reading_poly.comp (input.snd'.prod term.snd')
  have times : ComputableInPolyTime (fun p : F × F => p.1 * p.2) (encPair E E) E := .of_finite _
  have minus : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encPair E E) E := .of_finite _
  let product := times.comp (term.fst'.prod (bitValue.comp read))
  let values := mapWithInput (f := fun (p : Row × Clause Nat) t => t.1 * bit (reading p.2 t.2))
    (activeSupport_poly.comp (fst encRow R)) product
  exact minus.comp ((Contract.sum_poly.comp values).prod (rowRhs_poly.comp (fst encRow R)))

private abbrev ArmQuery := encPair Ready (encPair B R)

private theorem arm_poly : ComputableInPolyTime (fun p : (System × Nat) × Bool × Clause Nat =>
    arm p.1.1 p.1.2 p.2.1 p.2.2) ArmQuery B := by
  let q := fst ArmQuery encRow
  let row := snd ArmQuery encRow
  let front := (unary_to_binary.comp q.fst'.snd').prod q.snd'.fst'
  let allValues := cons' front q.snd'.snd'
  let evaluated := score_poly.comp (row.prod allValues)
  exact allWithInput (test := fun (p : (System × Nat) × Bool × Clause Nat) r =>
      score r ((p.1.2,p.2.1)::p.2.2) != 2)
    (fst Ready (encPair B R)).fst' (bne evaluated (const 2))

theorem admits_poly : ComputableInPolyTime (fun p : (System × Nat) × Clause Nat =>
    admits p.1.1 p.1.2 p.2) (encPair Ready R) B := by
  let query (b : Bool) := (fst Ready R).prod ((const (encOut := B) b).prod (snd Ready R))
  exact bool_or' (arm_poly.comp (query false)) (arm_poly.comp (query true))

theorem deny_poly : ComputableInPolyTime deny R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

theorem table_poly : ComputableInPolyTime (fun p : (System × Nat) × List Nat =>
    table p.1.1 p.1.2 p.2) TableQuery C := by
  let q := fst TableQuery D
  let d := snd TableQuery D
  let tag := label_poly.comp (q.snd'.prod d)
  let good := admits_poly.comp (q.fst'.prod tag)
  let denied := filterWithInput (test := fun (p : (System × Nat) × List Nat) d => !admits p.1.1 p.1.2 (label p.2 d))
    (const pairs) (bool_not.comp good)
  exact mapWithInput (f := fun (p : (System × Nat) × List Nat) d => deny (label p.2 d))
    denied (deny_poly.comp tag)

theorem compile_poly : ComputableInPolyTime (fun p : (Nat × System) × Nat =>
    compile p.1.1 p.1.2 p.2) J (encOption C) := by
  let api := fst Q U
  let pivot := snd Q U
  let request := api.snd'.prod pivot
  let outside := Peel.erase_poly.comp request
  let owners := Peel.owners_poly.comp request
  let slots := boundary_poly.comp ((api.fst'.prod owners).prod pivot)
  let cap := unary_le' ((length_list U).comp slots) (const 2)
  let enough := unary_le' ((length_list (encPair E U)).comp activeSupport_poly) (const 2)
  have short : ComputableInPolyTime (fun p : (Nat × System) × Nat =>
      (Peel.erase p.1.2 p.2).all available) J B :=
    allWithInput (test := fun (_ : (Nat × System) × Nat) r => available r) outside
      (enough.comp (snd J encRow))
  let residual := Contract.core_poly.comp outside
  let extra := table_poly.comp ((owners.prod pivot).prod slots)
  exact (bool_and' short cap).ite ((optionSome C).comp (listAppend' residual extra)) (const none)

theorem choose_poly : ComputableInPolyTime (fun p : Nat × System => choose p.1 p.2) Q (encOption U) :=
  findWithInput (test := fun (p : Nat × System) j => (compile p.1 p.2 j).isSome)
    (unary_range' (fst U S)) (optionIsSome compile_poly)

theorem resolve_poly : ComputableInPolyTime (fun p : Nat × System => resolve p.1 p.2) Q O := by
  let compiled := optionElimWithInput (body := fun (p : Nat × System) j => compile p.1 p.2 j)
    choose_poly (const none) compile_poly
  have run := optionElimWithInput (body := fun (_ : Nat × System) f => some (TwoSAT.solve f))
    compiled (const none) ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (snd Q C)))
  refine run.of_enc_eq ?_
  intro p
  cases h : choose p.1 p.2 with
  | none => simp [resolve,h]
  | some j => cases g : compile p.1 p.2 j <;> simp [resolve,h,g]

theorem finish_trimmed_poly : ComputableInPolyTime (fun p : Nat × System => finishTrimmed p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    (PairMasks.verdict_poly.comp (snd U S)) resolve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : PairMasks.verdict p.2 <;> simp [finishTrimmed,h])

theorem finish_poly : ComputableInPolyTime (fun p : Nat × System => finish p.1 p.2) Q O := by
  let after := finish_trimmed_poly.comp ((fst U S).prod Peel.trim_poly)
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    (PairMasks.verdict_poly.comp (snd U S)) after ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : PairMasks.verdict p.2 <;> simp [finish,h])

theorem fallback_poly : ComputableInPolyTime (fun p : Nat × System => fallback p.1 p.2) Q O := by
  let api := id'.prod (GuardImplicationTable.build_poly.comp (Contract.core_poly.comp (snd U S)))
  let rejected := (snd Q A).fst'
  let residual := finish_poly.comp ((fst Q A).fst'.prod Contract.reduce_poly)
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

end CanonicalResidual.ModThreeDense.PairMasks.Bucket
