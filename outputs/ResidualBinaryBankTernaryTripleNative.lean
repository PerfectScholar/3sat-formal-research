import ResidualBinaryBankTernaryTripleDecision
import ResidualBinaryBankTernaryCacheNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input encInput touches)
open CanonicalResidual.BoundedInputResolution (opposite without)
open TernaryPairs (without_poly opposite_poly touches_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1250000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev P := encPair encNat encNat
private abbrev E := encPair L R
private abbrev Es := encList E
private abbrev S := encPair E Es
private abbrev Ss := encList S
private abbrev U := encPair R L
private abbrev I := encPair U R
private abbrev Old := encList (encPair encNat R)
private abbrev Cache := encPair Old Ss
private abbrev X := encInput
private abbrev D := encPair Cache X
private abbrev O := encOption B

theorem remaining_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => remaining p.1 p.2)
    (encPair R R) R := by
  let ctx := fst (encPair R R) L
  let test := bool_not.comp (contains ctx.fst' (snd (encPair R R) L))
  exact filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => !p.1.contains l) (snd R R) test

private theorem afterUnit_poly : ComputableInPolyTime (fun p : Literal Nat × Clause Nat => afterUnit p.1 p.2)
    (encPair L R) (encOption R) := by
  let x := fst L R
  let r := snd L R
  let resolvent := without_poly.comp (r.prod (opposite_poly.comp x))
  exact (contains r x).ite (const none) ((optionSome R).comp resolvent)

private def packOne (p : Clause Nat × Clause Nat) : Option Exposure :=
  match p.2 with
  | [l] => some (l,p.1)
  | _ => none

private theorem packOne_poly : ComputableInPolyTime packOne (encPair R R) (encOption E) := by
  let selected := snd R R
  have first : ComputableInPolyTime (List.head? (α := Literal Nat)) R (encOption L) := by
    exact (findWithInput (test := fun (_ : Clause Nat) (_ : Literal Nat) => true)
      (id' (encIn := R)) (const true)).of_enc_eq (fun xs => by cases xs <;> rfl)
  let got := optionMapWithInput (f := fun (p : Clause Nat × Clause Nat) l => (l,p.1))
    (first.comp selected) ((snd (encPair R R) L).prod (fst (encPair R R) L).fst')
  let one := beq ((length_list L).comp selected) (const (encOut := encUnary) 1)
  exact (one.ite got (const none)).of_enc_eq (fun p => by
    rcases p with ⟨r,_ | ⟨l,_ | ⟨m,tail⟩⟩⟩ <;> simp [packOne])

theorem exposure_poly : ComputableInPolyTime (fun p : (Clause Nat × Literal Nat) × Clause Nat =>
    exposure p.1.1 p.1.2 p.2) I (encOption E) := by
  let ctx := fst U R
  let r := snd U R
  let after := afterUnit_poly.comp (ctx.snd'.prod (remaining_poly.comp (ctx.fst'.prod r)))
  let out := packOne_poly.comp ((fst I R).snd'.prod (snd I R))
  let run := optionElimWithInput (body := fun (p : (Clause Nat × Literal Nat) × Clause Nat) s =>
      packOne (p.2,s)) after (const (encOut := encOption E) none) out
  apply run.of_enc_eq
  intro p
  simp only [exposure,Function.comp_apply]
  cases result : afterUnit p.1.2 (remaining p.1.1 p.2) with
  | none => rfl
  | some row => cases row with
    | nil => rfl
    | cons l tail => cases tail <;> rfl

theorem filterMapWith {A V W : Type} {encA : A ↪ List Bool} {encV : V ↪ List Bool}
    {encW : W ↪ List Bool} {items : A → List V} {model : A → V → Option W}
    (listTime : ComputableInPolyTime items encA (encList encV))
    (modelTime : ComputableInPolyTime (fun p : A × V => model p.1 p.2) (encPair encA encV) (encOption encW)) :
    ComputableInPolyTime (fun a => (items a).filterMap (model a)) encA (encList encW) := by
  have singleton : ComputableInPolyTime Option.toList (encOption encW) (encList encW) := by
    let run := optionElimWithInput (body := fun (_ : Option W) w => [w]) (id' (encIn := encOption encW))
      (const []) (cons' (snd (encOption encW) encW) (const []))
    exact run.of_enc_eq (fun p => by cases p <;> rfl)
  let run := flatMapWithInput (f := fun a v => (model a v).toList) listTime (singleton.comp modelTime)
  have same (a : A) (xs : List V) : xs.filterMap (model a) = xs.flatMap (fun v => (model a v).toList) := by
    induction xs with
    | nil => rfl
    | cons v tail ih => cases h : model a v <;> simp [ih,h]
  exact run.of_enc_eq (fun a => congrArg (encList encW) (same a (items a)))

theorem buildSeed_poly : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Literal Nat =>
    buildSeed p.1.1 p.1.2 p.2) (encPair (encPair C R) L) S := by
  let K := encPair (encPair C R) L
  let source := (fst (encPair C R) L).fst'
  let x := snd (encPair C R) L
  let res := without_poly.comp ((fst (encPair C R) L).snd'.prod x)
  let p := fst K R
  let test := exposure_poly.comp (((res.comp p).prod (x.comp p)).prod (snd K R))
  let each := filterMapWith (model := fun (p : (CNF Nat × Clause Nat) × Literal Nat) r =>
    exposure (without p.2 p.1.2) p.2 r) source test
  exact (x.prod res).prod each

theorem cache_poly : ComputableInPolyTime cache C Ss := by
  let each := mapWithInput (f := fun (p : CNF Nat × Clause Nat) x => buildSeed p.1 p.2 x)
    (snd C R) buildSeed_poly
  exact flatMapWithInput id' each

private theorem visible_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Seed => visible p.1 p.2)
    (encPair P S) (encList L) := by
  let K := encPair P S
  let input := fst K E
  let e := snd K E
  let test := bool_not.comp (touches_poly.comp (input.fst'.prod e.snd'))
  let chosen := filterWithInput (test := fun (p : (Nat × Nat) × Seed) (e : Exposure) => !touches p.1 e.2)
    (snd P S).snd' test
  exact (map (fst L R)).comp chosen

private theorem conflicts_poly : ComputableInPolyTime conflicts (encList L) B := by
  let K := encList L
  exact anyWithInput (test := fun (ls : List (Literal Nat)) l => ls.contains (opposite l)) id'
    (contains (fst K L) (opposite_poly.comp (snd K L)))

theorem collect_poly : ComputableInPolyTime (fun p : List Seed × (Nat × Nat) => collect p.1 p.2)
    (encPair Ss P) C := by
  let K := encPair Ss P
  let ctx := fst K S
  let seed := snd K S
  let ends := ctx.snd'
  let scope := cons' seed.fst'.fst' seed.fst'.snd'
  let off := bool_not.comp (touches_poly.comp (ends.prod scope))
  let conflict := conflicts_poly.comp (visible_poly.comp (ends.prod seed))
  let used := filterWithInput (test := fun (p : List Seed × (Nat × Nat)) s => checked p.2 s)
    (fst Ss P) (bool_and' off conflict)
  exact (map (fst E Es).snd').comp used

theorem banks_poly : ComputableInPolyTime (fun p : (List TernaryPairs.Evidence × List Seed) × Input =>
    banks p.1.1 p.1.2 p.2) D (encList C) := by
  let supplied := fst Cache X
  let input := snd Cache X
  let endpoints := input.snd'
  let old := TernaryPairs.exterior_poly.comp (supplied.fst'.prod endpoints)
  let new := collect_poly.comp (supplied.snd'.prod endpoints)
  let base := listAppend' old new
  let K := encPair C (encList C)
  let append := mapWithInput (f := fun (p : CNF Nat × Banks) b => p.1 ++ b) (snd C (encList C))
    (listAppend' (fst K C).fst' (snd K C))
  exact append.comp (base.prod (JointPivot.pool_poly.comp input))

theorem projectWith_poly : ComputableInPolyTime (fun p : (List TernaryPairs.Evidence × List Seed) × Input =>
    projectWith p.1.1 p.1.2 p.2) D (encOption C) :=
  optionMapWithInput (f := fun (p : (List TernaryPairs.Evidence × List Seed) × Input) g => finish p.2 g)
    (summary_poly.comp banks_poly) (finish_poly.comp ((fst D C).snd'.prod (snd D C)))

theorem decideWith_poly : ComputableInPolyTime (fun p : (List TernaryPairs.Evidence × List Seed) × Input =>
    decideWith p.1.1 p.1.2 p.2) D O := by
  let run := optionElimWithInput (body := fun (_ : (List TernaryPairs.Evidence × List Seed) × Input) g =>
    TwoTerminal.finishBinary g) projectWith_poly (const (encOut := O) none)
    (TwoTerminal.finishBinary_poly.comp (snd D C))
  exact run.of_enc_eq (fun p => by unfold decideWith; cases projectWith p.1.1 p.1.2 p.2 <;> rfl)

attribute [local irreducible] decideWith in
theorem scanWith_poly : ComputableInPolyTime (fun p : CNF Nat × (List TernaryPairs.Evidence × List Seed) =>
    scanWith p.1 p.2.1 p.2.2) (encPair C Cache) O := by
  let K := encPair C Cache
  let data := fst K P
  have args : ComputableInPolyTime (fun p : (CNF Nat × (List TernaryPairs.Evidence × List Seed)) × (Nat × Nat) =>
      (p.1.2,(p.1.1,p.2))) (encPair K P) D := data.snd'.prod (data.fst'.prod (snd K P))
  have test : ComputableInPolyTime (fun p : (CNF Nat × (List TernaryPairs.Evidence × List Seed)) × (Nat × Nat) =>
      decideWith p.1.2.1 p.1.2.2 (p.1.1,p.2)) (encPair K P) O := decideWith_poly.comp args
  exact findSome_poly (encA := P) (encO := B)
    (offer := fun p u => decideWith p.2.1 p.2.2 (p.1,u))
    (PairUniversalErase.pairs_poly.comp (fst C Cache)) test

attribute [local irreducible] scanWith cache TernaryPairs.catalogue in
theorem probe_poly : ComputableInPolyTime probe C O := by
  have prep : ComputableInPolyTime (fun f : CNF Nat => (f,(TernaryPairs.catalogue f,cache f)))
      C (encPair C Cache) := id'.prod (TernaryPairs.catalogue_poly.prod cache_poly)
  have search : ComputableInPolyTime (fun f => scanWith f (TernaryPairs.catalogue f) (cache f)) C O :=
    scanWith_poly.comp prep
  unfold probe
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite search (const (encOut := O) none)

theorem solve_poly : ComputableInPolyTime solve C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly TernaryPairs.sharedSolve_poly probe_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryBankHull

set_option maxHeartbeats 1100000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

def probeTripleFrame (f : ParityCNF) : Option Bool :=
  (reduce f).bind LearnedFrame.TernaryTriples.solve

theorem probeTripleFrame_exact {f : ParityCNF} {b : Bool} (hit : probeTripleFrame f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨q,projected,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (LearnedFrame.TernaryTriples.solve_sound answer).trans (reduce_exact projected)

theorem probeTripleFrame_poly :
    ComputableInPolyTime probeTripleFrame encParityCNF (encOption encBool) := by
  let run := optionElimWithInput (body := fun (_ : ParityCNF) q => LearnedFrame.TernaryTriples.solve q)
    reduce_poly (const (encOut := encOption encBool) none)
    (LearnedFrame.TernaryTriples.solve_poly.comp (snd encParityCNF encCNF))
  exact run.of_enc_eq (fun f => by unfold probeTripleFrame; cases reduce f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
