import ModThreePairMasksRelativeBucket
import ModThreePairMasksBucketNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev S := encSystem
private abbrev Us := encList U
private abbrev O := encOption B
private abbrev D := encPair B (encPair B B)
private abbrev Entry := encPair R O
private abbrev EntriesCode := encList Entry
private abbrev Query := encPair C (encPair S U)
private abbrev TableQuery := encPair Query Us

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private theorem words_poly : ComputableInPolyTime words Us C := by
  let context := fst Us D
  let d := snd Us D
  let bs := cons' d.fst' (cons' d.snd'.fst' (cons' d.snd'.snd' (const [])))
  let ns := (map unary_to_binary).comp context
  exact (mapWithInput (f := fun (ns : List Nat) p => ns.zip [p.1,p.2.1,p.2.2])
    (const patterns) (((zip N B).comp (ns.prod bs)).of_enc_eq (fun _ => by simp))).of_enc_eq (fun _ => rfl)

private theorem units_poly : ComputableInPolyTime units R C := map (cons' id' (const []))

theorem feasible_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => feasible p.1 p.2)
    (encPair C R) B :=
  TwoSAT.computableInPolyTime_solve.comp (listAppend' (fst C R) (units_poly.comp (snd C R)))

private theorem classify_poly : ComputableInPolyTime
    (fun p : (CNF Nat × System × Nat) × Clause Nat => classify p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair Query R) O := by
  let f := (fst Query R).fst'
  let group := (fst Query R).snd'
  let w := snd Query R
  let good := feasible_poly.comp (f.prod w)
  let answer := Bucket.admits_poly.comp (group.prod w)
  exact good.ite ((optionSome B).comp answer) (const none)

private theorem readings_poly : ComputableInPolyTime
    (fun p : (CNF Nat × System × Nat) × List Nat => readings p.1.1 p.1.2.1 p.1.2.2 p.2)
    TableQuery EntriesCode := by
  let q := fst TableQuery R
  let w := snd TableQuery R
  exact mapWithInput (f := fun (p : (CNF Nat × System × Nat) × List Nat) w =>
    (w,classify p.1.1 p.1.2.1 p.1.2.2 w))
    (words_poly.comp (snd Query Us)) (w.prod (classify_poly.comp (q.fst'.prod w)))

private theorem select_poly (b : Bool) : ComputableInPolyTime (select b) EntriesCode C := by
  let kept := filterWithInput (test := fun (_ : List (Clause Nat × Option Bool)) e => e.2 == some b)
    id' (beq (snd EntriesCode Entry).snd' (const (some b)))
  exact (map (fst R O)).comp kept

private theorem cuts_poly : ComputableInPolyTime cuts R C := by
  let take (n : Nat) := listTakeWithInput (id' (encIn := R)) (const (encOut := U) n)
  let drop (n : Nat) := listDropWithInput (id' (encIn := R)) (const (encOut := U) n)
  exact cons' (take 2) (cons' (drop 1) (cons' (listAppend' (take 1) (drop 2)) (const [])))

private theorem covered_poly : ComputableInPolyTime (fun p : Clause Nat × List (Clause Nat) =>
    covered p.1 p.2) (encPair R C) B := by
  let q := encPair R C
  let test := encPair q R
  let row := (fst test L).snd'
  let contains := anyWithInput (test := fun (p : ((Clause Nat × List (Clause Nat)) × Clause Nat) × Literal Nat) x =>
    x == p.2) row (beq (snd (encPair test L) L) (fst (encPair test L) L).snd')
  have all : ComputableInPolyTime (fun p : (Clause Nat × List (Clause Nat)) × Clause Nat =>
      p.1.1.all p.2.contains) test B := by
    let computed := allWithInput (test := fun (p : (Clause Nat × List (Clause Nat)) × Clause Nat) x =>
      p.2.any (fun l => l == x)) (fst q R).fst' contains
    exact computed.of_enc_eq (fun _ => by simp only [List.any_beq'])
  exact anyWithInput (test := fun (p : Clause Nat × List (Clause Nat)) w => p.1.all w.contains) (snd R C) all

theorem reason_poly : ComputableInPolyTime (fun p : List (Clause Nat) × Clause Nat =>
    reason p.1 p.2) (encPair C R) (encOption R) := by
  let q := encPair C R
  let args := (snd q R).prod (fst q R).fst'
  exact findWithInput (test := fun (p : List (Clause Nat) × Clause Nat) u => !covered u p.1)
    (cuts_poly.comp (snd C R)) (bool_not.comp (covered_poly.comp args))

private theorem explain_poly : ComputableInPolyTime (fun p : List (Clause Nat) × List (Clause Nat) =>
    explain p.1 p.2) (encPair C C) (encOption C) := by
  let result := encOption R
  let results := encList result
  let q := encPair C C
  let args := fst q R
  let reasons := mapWithInput (f := fun (p : List (Clause Nat) × List (Clause Nat)) w => reason p.1 w)
    (snd C C) (reason_poly.comp (args.fst'.prod (snd q R)))
  let check := allWithInput (test := fun (_ : List (Option (Clause Nat))) r => r.isSome)
    id' (optionIsSome (snd results result))
  let item := snd results result
  let singleton := optionElimWithInput (body := fun (_ : List (Option (Clause Nat)) × Option (Clause Nat)) c =>
    [Bucket.deny c]) item (const []) (cons' (Bucket.deny_poly.comp (snd (encPair results result) R)) (const []))
  let emitted := flatMapWithInput (f := fun (_ : List (Option (Clause Nat))) r =>
    r.elim [] (fun c => [Bucket.deny c])) id' singleton
  have canonical (xs : List (Option (Clause Nat))) :
      (xs.flatMap (fun r => r.elim [] (fun c => [Bucket.deny c]))) =
        (xs.filterMap id).map Bucket.deny := by
    induction xs with
    | nil => rfl
    | cons r rs ih => cases r <;> simp [ih]
  exact ((check.ite ((optionSome C).comp emitted) (const none)).comp reasons).of_enc_eq
    (fun p => by simp [explain,Function.comp_def,canonical])

theorem plan_poly : ComputableInPolyTime
    (fun p : (CNF Nat × System × Nat) × List Nat => plan p.1.1 p.1.2.1 p.1.2.2 p.2)
    TableQuery (encOption C) :=
  explain_poly.comp (((select_poly true).prod (select_poly false)).comp readings_poly)

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative
