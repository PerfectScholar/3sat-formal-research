import ResidualLocalHornProjectionContraction
import ResidualHornOrientationNative

namespace CanonicalResidual.LocalClauseRepair.HornProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardImplicationTable (encOracle vertices_poly)
open BinaryProjection (family phaseTables learned replaceWith family_poly phaseTables_poly learned_poly shape_poly
  replaceWith_poly bits)

set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encList C
private abbrev O := encOracle
private abbrev Os := encList O
private abbrev Table := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.Oracle
private abbrev J := encPair C R
private abbrev A := encPair Os C
private abbrev X := encPair A B
private abbrev Rq := encPair B R
private abbrev U := encOption C
private abbrev ER := encOption R
private abbrev Rs := encList ER
private abbrev K := encPair J A
private abbrev S := encPair K B

theorem selected_poly : ComputableInPolyTime (fun x : Bool × Clause Nat => selected x.1 x.2) Rq R := by
  let q := fst Rq L
  let l := snd Rq L
  exact filterWithInput (test := fun (x : Bool × Clause Nat) l => l.2 == x.1) (snd B R)
    (beq l.snd' q.fst')

theorem common_poly : ComputableInPolyTime (fun x : Bool × Clause Nat => common x.1 x.2) Rq R := by
  let q := fst Rq L
  let l := snd Rq L
  exact filterWithInput (test := fun (x : Bool × Clause Nat) l => l.2 != x.1) (snd B R)
    (bool_not.comp (beq l.snd' q.fst'))

attribute [local irreducible] selected common in
theorem options_poly : ComputableInPolyTime (fun x : Bool × Clause Nat => options x.1 x.2) Rq C := by
  let row := snd R R
  let choices := mapWithInput (f := fun (x : Clause Nat × Clause Nat) l => l :: x.1)
    row (cons' (snd (encPair R R) L) (fst (encPair R R) L).fst')
  exact (cons' (fst R R) choices).comp (common_poly.prod selected_poly)

theorem joinRows_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => joinRows x.1 x.2)
    (encPair C C) C := by
  let ctx := encPair C C
  let one := fst (encPair ctx R) R
  let right := snd (encPair ctx R) R
  let merged := (AutarkyProfile.dedup_poly L).comp (listAppend' one.snd' right)
  let appendAll := mapWithInput (f := fun (x : (CNF Nat × CNF Nat) × Clause Nat) r => (x.2 ++ r).dedup)
    (fst ctx R).snd' merged
  let flatten := flatMapWithInput (f := fun (x : CNF Nat × CNF Nat) l => x.2.map (fun r => (l ++ r).dedup))
    (fst C C) appendAll
  exact (AutarkyProfile.dedup_poly R).comp flatten

attribute [local irreducible] joinRows in
theorem unionAt_poly (n : Nat) : ComputableInPolyTime (unionAt n) P C := by
  induction n with
  | zero => exact const ([[]] : CNF Nat)
  | succ n ih =>
    let problem := (headD (encA := C) (encL := P) []).prod (ih.comp (tail (encA := C)))
    let recurse := joinRows_poly.comp problem
    exact (ite' (listIsEmpty' C) (const ([[]] : CNF Nat)) recurse).of_enc_eq
      (fun ps => by cases ps <;> rfl)

attribute [local irreducible] exteriorBinary unionAt in
theorem rawWith_poly : ComputableInPolyTime (fun x : Job × Profiles => rawWith x.1 x.2) (encPair J P) C :=
  listAppend' (exteriorBinary_poly.comp (fst J P)) ((unionAt_poly 8).comp (snd J P))

attribute [local irreducible] family phaseTables rawWith in
theorem prepare_poly : ComputableInPolyTime prepare J A :=
  (phaseTables_poly.prod rawWith_poly).comp ((id' (encIn := J)).prod family_poly)

attribute [local irreducible] options learned in
theorem chooseRow_poly : ComputableInPolyTime (fun x : (List Table × Bool) × Clause Nat => chooseRow x.1.1 x.1.2 x.2)
    (encPair (encPair Os B) R) ER := by
  let D := encPair (encPair Os B) R
  let opts := options_poly.comp ((fst (encPair Os B) R).snd'.prod (snd (encPair Os B) R))
  let test := learned_poly.comp ((fst D R).fst'.fst'.prod (snd D R))
  exact findWithInput (test := fun (x : (List Table × Bool) × Clause Nat) r => learned x.1.1 r) opts test

attribute [local irreducible] chooseRow in
theorem reports_poly : ComputableInPolyTime (fun x : Plan × Bool => reports x.1 x.2) X Rs := by
  let ctx := fst X R
  let q := (ctx.fst'.fst'.prod ctx.snd').prod (snd X R)
  exact mapWithInput (f := fun (x : Plan × Bool) r => chooseRow x.1.1 x.2 r)
    (fst A B).snd' (chooseRow_poly.comp q)

theorem assemble_poly : ComputableInPolyTime assemble Rs U := by
  let item := snd Rs ER
  let all := allWithInput (test := fun (_ : List (Option (Clause Nat))) r => r.isSome) id' (optionIsSome item)
  let one := optionElimWithInput (body := fun (_ : List (Option (Clause Nat)) × Option (Clause Nat)) r => [r])
    item (const (encOut := C) []) (cons' (snd (encPair Rs ER) R) (const (encOut := C) []))
  let flat := flatMapWithInput (f := fun (_ : List (Option (Clause Nat))) r => r.toList) id'
    (one.of_enc_eq (fun p => by cases p.2 <;> rfl))
  have payload : ComputableInPolyTime (fun rs : List (Option (Clause Nat)) => rs.filterMap id) Rs C :=
    flat.of_enc_eq (fun rs => by
      apply congrArg C
      induction rs with
      | nil => rfl
      | cons r rest ih =>
        cases r with
        | none => exact ih
        | some c => exact congrArg (c :: ·) ih)
  exact ite' all ((optionSome C).comp payload) (const none)

attribute [local irreducible] assemble reports in
theorem compile_poly : ComputableInPolyTime (fun x : Plan × Bool => compile x.1 x.2) X U :=
  assemble_poly.comp reports_poly

theorem canonical_poly : ComputableInPolyTime (fun x : Job × CNF Nat => canonical x.1 x.2) (encPair J C) C := by
  let ctx := encPair R C
  let data := fst ctx R
  let row := snd ctx R
  let litEnv := fst (encPair ctx R) L
  let lit := snd (encPair ctx R) L
  let rebuild := filterWithInput (test := fun (x : (Clause Nat × CNF Nat) × Clause Nat) l => x.2.contains l)
    data.fst' (contains litEnv.snd' lit)
  let rebuildAll := mapWithInput (f := fun (x : Clause Nat × CNF Nat) r => x.1.filter r.contains)
    (snd R C) rebuild
  let roster := vertices_poly.comp (fst J C).fst'
  exact (AutarkyProfile.dedup_poly R).comp (rebuildAll.comp (roster.prod (snd J C)))

attribute [local irreducible] compile canonical replaceWith bits in
theorem candidate_poly : ComputableInPolyTime (fun x : (Job × Plan) × Bool => candidate x.1.1 x.1.2 x.2) S U := by
  let arg := fst K B
  let compiled := compile_poly.comp (arg.snd'.prod (snd K B))
  let ctx := fst S C
  let q := ctx.fst'.fst'
  let contraction := replaceWith_poly.comp (q.prod (canonical_poly.comp (q.prod (snd S C))))
  let shrink := unary_lt' ((encoding_length C).comp contraction) ((encoding_length C).comp q.fst')
  have shorter : ComputableInPolyTime (fun x : ((Job × Plan) × Bool) × CNF Nat =>
      let g := replaceWith x.1.1.1 (canonical x.1.1.1 x.2)
      if bits g < bits x.1.1.1.1 then some g else none) (encPair S C) U :=
    (ite_decide shrink ((optionSome C).comp contraction) (const none)).of_enc_eq (fun _ => by simp [bits])
  let result := optionElimWithInput
    (body := fun (x : (Job × Plan) × Bool) original =>
      let g := replaceWith x.1.1 (canonical x.1.1 original)
      if bits g < bits x.1.1.1 then some g else none)
    compiled (const none) shorter
  exact result.of_enc_eq (fun x => by
    cases answer : compile x.1.2 x.2 with
    | none => simp [candidate,answer]
    | some r =>
      by_cases smaller : bits (replaceWith x.1.1 (canonical x.1.1 r)) < bits x.1.1.1 <;>
        simp [candidate,answer,Option.filter,smaller])

attribute [local irreducible] candidate prepare BinaryProjection.shape in
theorem project_poly : ComputableInPolyTime project J U := by
  let prepared := (id' (encIn := J)).prod prepare_poly
  let first := candidate_poly.comp (id'.prod (const (encOut := B) true))
  let second := candidate_poly.comp (id'.prod (const (encOut := B) false))
  let fall := optionElimWithInput (body := fun (_ : Job × Plan) g => some g)
    first second ((optionSome C).comp (snd K C))
  let branch := (ite' BinaryProjection.shape_poly (fall.comp prepared) (const none))
  exact branch.of_enc_eq (fun q => by
    cases syntaxOk : BinaryProjection.shape q with
    | false => simp [project,syntaxOk]
    | true => cases h : candidate q (prepare q) true <;> simp [project,syntaxOk,h])

attribute [local irreducible] project in
theorem pick_poly : ComputableInPolyTime pick C U :=
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    (id' (encIn := C)) project_poly

attribute [local irreducible] pick in
theorem step_poly : ComputableInPolyTime step C C := optionGetDWithInput pick_poly id'

attribute [local irreducible] step in
theorem saturate_poly : ComputableInPolyTime saturate C C :=
  iterateWith (par := fun f : CNF Nat => f) (step := fun _ => step) id' (encoding_length C) id'
    (step_poly.comp (snd C C)) PolyBounded.self (fun f n _ => iteration_bits f n)

open PhaseJoin.Cofactor.HornBlock.Orientation (decideHorn decideHorn_spec decideHorn_poly)

def finish (f : CNF Nat) : Option Bool :=
  (decideHorn f).orElse (fun _ => BinaryProjection.run f)

theorem finish_exact {f : CNF Nat} {b : Bool} (answer : finish f = some b) : b = true ↔ f.Satisfiable := by
  cases ready : decideHorn f with
  | none => exact BinaryProjection.run_exact (by simpa [finish,ready] using answer)
  | some c =>
    have h : c = b := by simpa [finish,ready] using answer
    exact ((decideHorn_spec f b).mp (ready.trans (congrArg some h))).2

attribute [local irreducible] decideHorn BinaryProjection.run in
theorem finish_poly : ComputableInPolyTime finish C (encOption B) := by
  let trial := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    decideHorn_poly BinaryProjection.run_poly ((optionSome B).comp (snd C B))
  exact trial.of_enc_eq (fun f => by cases h : decideHorn f <;> simp [finish,h])

def run (f : CNF Nat) : Option Bool :=
  (BinaryProjection.run f).orElse (fun _ => finish (saturate f))

theorem run_exact {f : CNF Nat} {b : Bool} (answer : run f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : BinaryProjection.run f with
  | none =>
    have new : finish (saturate f) = some b := by simpa [run,prior] using answer
    exact (finish_exact new).trans (saturate_exact f)
  | some c => exact BinaryProjection.run_exact (prior.trans (by simpa [run,prior] using answer))

theorem run_extends {f : CNF Nat} {b : Bool} (old : BinaryProjection.run f = some b) : run f = some b := by
  simp [run,old]

attribute [local irreducible] BinaryProjection.run saturate in
theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  let merged := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    BinaryProjection.run_poly (finish_poly.comp saturate_poly) ((optionSome B).comp (snd C B))
  exact merged.of_enc_eq (fun f => by cases h : BinaryProjection.run f <;> simp [run,h])

end CanonicalResidual.LocalClauseRepair.HornProjection
