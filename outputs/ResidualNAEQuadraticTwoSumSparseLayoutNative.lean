import ResidualNAEQuadraticTwoSumSparseLayout
import ResidualNAEQuadraticTwoSumMatchSidesNative
import ResidualNAEQuadraticTwoSumCycleProfilesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 960000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev Ss := Match.sidesCode
private abbrev W := Match.rowsCode
private abbrev D := Match.sourceCode
private abbrev L := Match.layoutCode
private abbrev R := Match.rateCode
private abbrev Rs := encList R
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev O := encOption L
private abbrev E := encPair K K
private abbrev C := Match.candidateCode
private abbrev Subject := List Coupling × List Key

theorem edge_read_poly : ComputableInPolyTime (fun p : (List Coupling × Layout) × (Key × Key) =>
    (p.2.2 != p.2.1) && (bias p.1.1 p.2.1 p.2.2 != rate p.1.2 p.2.1 p.2.2))
    (encPair (encPair W L) E) B := by
  let env := fst (encPair W L) E
  let pair := snd (encPair W L) E
  let notSelf := bool_not.comp (beq pair.snd' pair.fst')
  let found := Match.bias_read_poly.comp (env.fst'.prod pair)
  let expected := Cycle.rate_poly.comp (env.snd'.prod pair)
  exact bool_and' notSelf (bool_not.comp (beq found expected))

private theorem neighbours_poly : ComputableInPolyTime (fun p : Match.Candidate × Key =>
    Match.neighbours p.1.1.1 p.1.2 p.1.1.2 p.2) (encPair C K) Ks := by
  let T := encPair C K
  let env := fst T K
  let es := env.fst'.fst'.fst'
  let cand := env.fst'.snd'
  let pair := env.snd'.prod (snd T K)
  let args := (es.prod cand).prod pair
  exact filterWithInput (test := fun (p : Match.Candidate × Key) (q : Key) =>
    (q != p.2) && (bias p.1.1.1 p.2 q != rate p.1.2 p.2 q))
    (fst C K).fst'.snd' (edge_read_poly.comp args)

private theorem degree_check_poly (d : Nat) : ComputableInPolyTime (fun p : Match.Candidate =>
    degreeCheck d p.1.1 p.1.2 p.2) C B := by
  let size := (length_list K).comp neighbours_poly
  exact allWithInput (test := fun (p : Match.Candidate) (k : Key) =>
    decide ((Match.neighbours p.1.1 p.2 p.1.2 k).length ≤ d)) (fst D L).snd'
    (unary_le' size (const d))

private theorem extend_short_poly : ComputableInPolyTime (fun p : List Key × List (List Key) =>
    extendShort p.1 p.2) (encPair Ks Ss) Ss := by
  let T := encPair Ks Ss
  let V := encPair T K
  let p := (fst V Ks).snd'
  let xs := snd V Ks
  let pairs := mapWithInput (f := fun (a : (List Key × List (List Key)) × Key) xs => a.2::xs)
    (fst T K).snd' (cons' p xs)
  let all := flatMapWithInput (f := fun (p : List Key × List (List Key)) (k : Key) =>
    p.2.map (k::·)) (fst Ks Ss) pairs
  exact listAppend' (const (encOut := Ss) [[]]) all

theorem short_poly (n : Nat) : ComputableInPolyTime (short n) Ks Ss := by
  induction n with
  | zero => exact const [[]]
  | succ n ih =>
    have iter := extend_short_poly.comp ((id' (encIn := Ks)).prod ih)
    exact iter.of_enc_eq (fun ps => congrArg Ss (short_succ n ps))

private abbrev Row := (Subject × List (List Key)) × Key
private abbrev RowCode := encPair (encPair D Ss) K

private theorem rates_in_row_poly : ComputableInPolyTime (fun p : Subject × Key =>
    ratesInRow p.1.1 p.1.2 p.2) (encPair D K) Is := by
  let T := encPair D K
  let p := fst T K
  let data := p.fst'.fst'.prod (p.snd'.prod (snd T K))
  have raw := mapWithInput (f := fun (p : Subject × Key) (q : Key) => bias p.1.1 p.2 q)
    (fst D K).snd' (Match.bias_read_poly.comp data)
  exact (Match.dedup_poly I (beq (fst I I) (snd I I))).comp raw

private abbrev Repair := ((Subject × Key) × Int) × List Key
private abbrev RepairCode := encPair (encPair (encPair D K) I) Ks

private theorem classify_poly : ComputableInPolyTime (fun p : Repair =>
    classify p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) RepairCode Ks := by
  let env := fst RepairCode K
  let source := env.fst'.fst'.fst'
  let p := env.fst'.fst'.snd'
  let q := snd RepairCode K
  let data := source.fst'.prod (p.prod q)
  let w := env.fst'.snd'
  let guessed := beq (Match.bias_read_poly.comp data) w
  let flipped := contains env.snd' q
  let result := bool_xor.comp (guessed.prod flipped)
  let roster := (fst (encPair (encPair D K) I) Ks).fst'.fst'.snd'
  exact filterWithInput (test := fun (x : Repair) (q : Key) =>
    (q == x.1.1.2) || ((bias x.1.1.1.1 x.1.1.2 q == x.1.2) ^^ x.2.contains q))
    roster (bool_or' (beq q p) result)

private theorem masks_for_rate_poly : ComputableInPolyTime (fun p : Row × Int =>
    p.1.1.2.map (classify p.1.1.1.1 p.1.1.1.2 p.1.2 p.2)) (encPair RowCode I) Ss := by
  let X := encPair RowCode I
  let env := fst X Ks
  let p := env.fst'.snd'
  let row := env.fst'.fst'.fst'.prod p
  have args : ComputableInPolyTime (fun p : (Row × Int) × List Key =>
    (((p.1.1.1.1,p.1.1.2),p.1.2),p.2)) (encPair X Ks) RepairCode :=
    ((row.prod env.snd').prod (snd X Ks))
  let changes := (fst RowCode I).fst'.snd'
  have scan := ComputableInPolyTime.comp (encMid := RepairCode) classify_poly args
  exact mapWithInput (f := fun (p : Row × Int) (fixes : List Key) =>
    classify p.1.1.1.1 p.1.1.1.2 p.1.2 p.2 fixes) changes scan

private theorem anchor_sides_poly : ComputableInPolyTime (fun p : Row =>
    anchorSides p.1.1.1 p.1.1.2 p.1.2 p.2) RowCode Ss := by
  let roster := (fst (encPair D Ss) K).fst'.prod (snd (encPair D Ss) K)
  have raw := flatMapWithInput (f := fun (p : Row) (w : Int) =>
    p.1.2.map (classify p.1.1.1 p.1.1.2 p.2 w)) (rates_in_row_poly.comp roster) masks_for_rate_poly
  exact raw.of_enc_eq (fun _ => rfl)

theorem large_sides_poly (d : Nat) : ComputableInPolyTime (fun p : Subject =>
    largeSides d p.1 p.2) D Ss := by
  let flips := (short_poly d).comp (snd W Ks)
  let src := fst D K
  have job : ComputableInPolyTime (fun p : Subject × Key => ((p.1,short d p.1.2),p.2)) (encPair D K) RowCode :=
    (src.prod (flips.comp src)).prod (snd D K)
  have each := ComputableInPolyTime.comp (encMid := RowCode) anchor_sides_poly job
  have raw := flatMapWithInput (f := fun (p : Subject) (q : Key) =>
    anchorSides p.1 p.2 (short d p.2) q) (snd W Ks) each
  exact ((Match.dedup_poly Ks (beq (fst Ks Ks) (snd Ks Ks))).comp raw).of_enc_eq (fun _ => rfl)

private theorem bank_poly : ComputableInPolyTime (fun p : Subject => rateBank p.1 p.2) D Is := by
  let c := encPair D K
  let row := fst c K
  let data := row.fst'.fst'.prod (row.snd'.prod (snd c K))
  have one := mapWithInput (f := fun (p : Subject × Key) (q : Key) => bias p.1.1 p.2 q)
    (fst D K).snd' (Match.bias_read_poly.comp data)
  have raw := flatMapWithInput (f := fun (p : Subject) (q : Key) => p.2.map (bias p.1 q)) (snd W Ks) one
  exact (Match.dedup_poly I (beq (fst I I) (snd I I))).comp (cons' (const 0) raw)

private theorem rates_poly : ComputableInPolyTime rates Is Rs := by
  let A := encPair Is I
  let T := encPair A I
  let env := fst T I
  let a := env.fst'.snd'
  let b := env.snd'
  let c := snd T I
  have last := mapWithInput (f := fun (p : (List Int × Int) × Int) (c : Int) => (p.1.2,p.2,c))
    (fst A I).fst' (a.prod (b.prod c))
  have rows := flatMapWithInput (f := fun (p : List Int × Int) (b : Int) =>
    p.1.map (fun c => (p.2,b,c))) (fst Is I) last
  exact flatMapWithInput (f := fun (p : List Int) (a : Int) =>
    p.flatMap (fun b => p.map (fun c => (a,b,c)))) id' rows

private abbrev Trial := (Subject × List Rates) × List Key
private abbrev TrialCode := encPair (encPair D Rs) Ks

private theorem try_side_poly (d : Nat) : ComputableInPolyTime (fun p : Trial =>
    trySide d p.1.1.1 p.1.1.2 p.1.2 p.2) TrialCode O := by
  let root := fst TrialCode R
  let cfg := root.fst'.fst'
  let row := root.snd'.prod (snd TrialCode R)
  let args := cfg.prod row
  have found := findWithInput (test := fun (p : Trial) (r : Rates) => degreeCheck d p.1.1.1 p.1.1.2 (p.2,r))
    (fst (encPair D Rs) Ks).snd' ((degree_check_poly d).comp args)
  exact optionMapWithInput (f := fun (p : Trial) (r : Rates) => (p.2,r)) found
    ((fst TrialCode R).snd'.prod (snd TrialCode R))

private theorem first_via_find {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.find? (fun a => (f a).isSome)).elim none f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h,ih]

private theorem first_layout_poly (d : Nat) : ComputableInPolyTime (fun p : (Subject × List Rates) × List (List Key) =>
    firstLayout d p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair (encPair D Rs) Ss) O := by
  let Base := encPair (encPair D Rs) Ss
  let run := (try_side_poly d).comp ((fst Base Ks).fst'.prod (snd Base Ks))
  let accepted := optionIsSome run
  let pick := findWithInput (test := fun (p : (Subject × List Rates) × List (List Key)) (side : List Key) =>
    (trySide d p.1.1.1 p.1.1.2 p.1.2 side).isSome) (snd (encPair D Rs) Ss) accepted
  exact (optionElimWithInput (body := fun (p : (Subject × List Rates) × List (List Key)) (side : List Key) =>
    trySide d p.1.1.1 p.1.1.2 p.1.2 side) pick (const none) run).of_enc_eq (fun p =>
    congrArg O (first_via_find (trySide d p.1.1.1 p.1.1.2 p.1.2) p.2).symm)

theorem discover_poly (d : Nat) : ComputableInPolyTime (fun p : Subject => discover d p.1 p.2) D O := by
  let bank := rates_poly.comp bank_poly
  let context := (id' (encIn := D)).prod bank
  let small := (first_layout_poly d).comp (context.prod ((short_poly (d+1)).comp (snd W Ks)))
  let wide := (first_layout_poly d).comp (context.prod (large_sides_poly d))
  let someLayout := (optionSome L).comp (snd D L)
  refine (optionElimWithInput (body := fun (_ : Subject) (l : Layout) => some l)
    small wide someLayout).of_enc_eq ?_
  intro p
  apply congrArg O
  cases h : firstLayout d p.1 p.2 (rates (rateBank p.1 p.2)) (short (d+1) p.2) <;>
    simp [discover,h]

#print axioms short_poly
#print axioms large_sides_poly
#print axioms discover_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
