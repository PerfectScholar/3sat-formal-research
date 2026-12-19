import ResidualNAEQuadraticTwoSumForestDiscover
import ResidualNAEQuadraticTwoSumForestPeelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 940000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev Ss := Match.sidesCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev Rate := Match.rateCode
private abbrev RatesCode := encList Rate
private abbrev PairCode := encPair K K
private abbrev Subject := List Coupling × List Key
private abbrev D := Match.sourceCode
private abbrev Out := encPair L Ks
private abbrev O := encOption Out

private theorem row_poly : ComputableInPolyTime (fun p : Subject × Key =>
    p.1.2.map (bias p.1.1 p.2)) (encPair D K) Is := by
  let row := fst (encPair D K) K
  let args := row.fst'.fst'.prod (row.snd'.prod (snd (encPair D K) K))
  exact mapWithInput (f := fun (p : Subject × Key) (q : Key) => bias p.1.1 p.2 q)
    (fst D K).snd' (Match.bias_read_poly.comp args)

private theorem dedup_rates : ComputableInPolyTime (List.eraseDups (α := Int)) Is Is :=
  Match.dedup_poly I (beq (fst I I) (snd I I))

private theorem weights_poly : ComputableInPolyTime (fun p : Subject => Sparse.rateBank p.1 p.2) D Is := by
  let all := flatMapWithInput (f := fun (p : Subject) (a : Key) => p.2.map (bias p.1 a)) (snd W Ks) row_poly
  exact dedup_rates.comp (cons' (const 0) all)

private theorem rates_poly : ComputableInPolyTime Sparse.rates Is RatesCode := by
  let Row := encPair Is I
  let Part := encPair Row I
  let p := fst Part I
  let a := p.fst'.snd'
  let b := p.snd'
  let c := snd Part I
  have step := mapWithInput (f := fun (p : (List Int × Int) × Int) (c : Int) => (p.1.2,p.2,c))
    (fst Row I).fst' (a.prod (b.prod c))
  have rows := flatMapWithInput (f := fun (p : List Int × Int) (b : Int) => p.1.map (fun c => (p.2,b,c)))
    (fst Is I) step
  exact flatMapWithInput (f := fun (p : List Int) (a : Int) => p.flatMap (fun b => p.map (fun c => (a,b,c)))) id' rows

private abbrev Raw := (Subject × (Key × Key)) × Int
private abbrev RawCode := encPair (encPair D PairCode) I

private theorem raw_poly : ComputableInPolyTime (fun p : Raw => rawSide p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
    RawCode Ks := by
  let env := fst RawCode K
  let es := env.fst'.fst'.fst'
  let a := env.fst'.snd'.fst'
  let b := env.fst'.snd'.snd'
  let goal := env.snd'
  let q := snd RawCode K
  let wa := Match.bias_read_poly.comp (es.prod (a.prod q))
  let wb := Match.bias_read_poly.comp (es.prod (b.prod q))
  exact filterWithInput (test := fun (p : Raw) (q : Key) => vote p.1.1.1 p.1.2.1 p.1.2.2 q p.2)
    (fst (encPair D PairCode) I).fst'.snd' (bool_and' (beq wa goal) (beq wb goal))

private abbrev Tagged := (List Key × (Key × Key)) × List Key
private abbrev TaggedCode := encPair (encPair Ks PairCode) Ks

private theorem retag_poly : ComputableInPolyTime (fun p : Tagged × List Key =>
    retag p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) (encPair TaggedCode Ks) Ks := by
  let T := encPair TaggedCode Ks
  let env := fst T K
  let q := snd T K
  let a := env.fst'.fst'.snd'.fst'
  let b := env.fst'.fst'.snd'.snd'
  let base := env.fst'.snd'
  let flips := env.snd'
  let force := bool_or' (beq q a) (beq q b)
  let edit := bool_xor.comp ((contains base q).prod (contains flips q))
  exact filterWithInput (test := fun (p : Tagged × List Key) (q : Key) =>
    ((q == p.1.1.2.1) || (q == p.1.1.2.2)) || (p.1.2.contains q ^^ p.2.contains q))
    (fst TaggedCode Ks).fst'.fst' (bool_or' force edit)

private theorem tag_all_poly : ComputableInPolyTime (fun p : Tagged × List (List Key) =>
    p.2.map (retag p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2)) (encPair TaggedCode Ss) Ss :=
  mapWithInput (f := fun (p : Tagged × List (List Key)) (xs : List Key) =>
    retag p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 xs) (snd TaggedCode Ss)
    (retag_poly.comp ((fst (encPair TaggedCode Ss) Ks).fst'.prod (snd (encPair TaggedCode Ss) Ks)))

private abbrev Anchor := (Subject × List (List Key)) × Key
private abbrev AnchorCode := encPair (encPair D Ss) K
private abbrev Weight := Anchor × Int
private abbrev WeightCode := encPair AnchorCode I
private abbrev Partner := Weight × Key
private abbrev PartnerCode := encPair WeightCode K

private theorem partner_poly : ComputableInPolyTime (fun p : Partner =>
    pairVariants p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.2 p.1.2) PartnerCode Ss := by
  let env := fst WeightCode K
  let a := env.fst'.snd'
  let b := snd WeightCode K
  let src := env.fst'.fst'.fst'
  let w := env.snd'
  let pair := a.prod b
  have req : ComputableInPolyTime (fun p : Partner =>
    ((p.1.1.1.1,(p.1.1.2,p.2)),p.1.2)) PartnerCode RawCode := (src.prod pair).prod w
  let mask := ComputableInPolyTime.comp (encMid := RawCode) raw_poly req
  have tag : ComputableInPolyTime (fun p : Partner =>
    (((p.1.1.1.1.2,(p.1.1.2,p.2)),rawSide p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2 p.2 p.1.2),p.1.1.1.2))
    PartnerCode (encPair TaggedCode Ss) := ((src.snd'.prod pair).prod mask).prod env.fst'.fst'.snd'
  exact (ComputableInPolyTime.comp (encMid := encPair TaggedCode Ss) tag_all_poly tag).of_enc_eq (fun _ => rfl)

private theorem with_weight_poly : ComputableInPolyTime (fun p : Weight =>
    (p.1.1.1.2.filter (· != p.1.2)).flatMap fun b =>
      pairVariants p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 b p.2) WeightCode Ss := by
  let w := fst WeightCode K
  let a := w.fst'.snd'
  let b := snd WeightCode K
  let roster := (fst AnchorCode I).fst'.fst'.snd'
  let partners := filterWithInput (test := fun (p : Weight) (b : Key) => b != p.1.2) roster (bool_not.comp (beq b a))
  exact flatMapWithInput (f := fun (p : Weight) (b : Key) =>
    pairVariants p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 b p.2) partners partner_poly

private theorem anchor_poly : ComputableInPolyTime (fun p : Anchor =>
    anchorVariants p.1.1.1 p.1.1.2 p.1.2 p.2) AnchorCode Ss := by
  let src := (fst (encPair D Ss) K).fst'.prod (snd (encPair D Ss) K)
  let revealed := dedup_rates.comp (row_poly.comp src)
  exact flatMapWithInput (f := fun (p : Anchor) (w : Int) =>
    (p.1.1.2.filter (· != p.2)).flatMap fun b => pairVariants p.1.1.1 p.1.1.2 p.1.2 p.2 b w)
    revealed with_weight_poly

theorem large_sides_poly : ComputableInPolyTime (fun p : Subject => largeSides p.1 p.2) D Ss := by
  let src := fst D K
  let flips := (Sparse.short_poly 3).comp (snd W Ks)
  have args : ComputableInPolyTime (fun p : Subject × Key => ((p.1,Sparse.short 3 p.1.2),p.2))
    (encPair D K) AnchorCode := (src.prod (flips.comp src)).prod (snd D K)
  let cb := ComputableInPolyTime.comp (encMid := AnchorCode) anchor_poly args
  let all := flatMapWithInput (f := fun (p : Subject) (a : Key) => anchorVariants p.1 p.2 (Sparse.short 3 p.2) a)
    (snd W Ks) cb
  exact ((Match.dedup_poly Ks (beq (fst Ks Ks) (snd Ks Ks))).comp all).of_enc_eq (fun _ => rfl)

private theorem via_find {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.find? (fun a => (f a).isSome)).elim none f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases eq : f a <;> simp [eq,ih]

private theorem search_poly {α β γ : Type} {a : α ↪ List Bool} {b : β ↪ List Bool} {c : γ ↪ List Bool}
    {f : γ → α → Option β} {xs : γ → List α}
    (list : ComputableInPolyTime xs c (encList a))
    (callback : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair c a) (encOption b)) :
    ComputableInPolyTime (fun p => (xs p).findSome? (f p)) c (encOption b) := by
  let found := findWithInput (test := fun p v => (f p v).isSome) list (optionIsSome callback)
  exact (optionElimWithInput (body := f) found (const none) callback).of_enc_eq
    (fun p => congrArg (encOption b) (via_find (f p) (xs p)).symm)

private theorem trial_poly : ComputableInPolyTime (fun p : Match.Candidate => trial p.1.1 p.1.2 p.2)
    Match.candidateCode O :=
  optionMapWithInput (f := fun (p : Match.Candidate) order => (p.2,order)) peel_order_poly
    ((fst Match.candidateCode Ks).snd'.prod (snd Match.candidateCode Ks))

private abbrev Try := (Subject × List Rates) × List Key
private abbrev TryCode := encPair (encPair D RatesCode) Ks

private theorem try_poly : ComputableInPolyTime (fun p : Try =>
    p.1.2.findSome? (fun r => trial p.1.1.1 p.1.1.2 (p.2,r))) TryCode O := by
  let env := fst TryCode Rate
  have args : ComputableInPolyTime (fun p : Try × Rates => (p.1.1.1,(p.1.2,p.2)))
      (encPair TryCode Rate) Match.candidateCode := env.fst'.fst'.prod (env.snd'.prod (snd TryCode Rate))
  have one : ComputableInPolyTime (fun p : Try × Rates => trial p.1.1.1.1 p.1.1.1.2 (p.1.2,p.2))
      (encPair TryCode Rate) O :=
    (ComputableInPolyTime.comp (encMid := Match.candidateCode) trial_poly args).of_enc_eq (fun _ => rfl)
  exact search_poly (a := Rate) (b := Out) (c := TryCode) (xs := fun p : Try => p.1.2)
    (f := fun (p : Try) r => trial p.1.1.1 p.1.1.2 (p.2,r)) (fst (encPair D RatesCode) Ks).snd' one

private abbrev Batch := (Subject × List Rates) × List (List Key)
private abbrev BatchCode := encPair (encPair D RatesCode) Ss

private theorem first_poly : ComputableInPolyTime (fun p : Batch => first p.1.1.1 p.1.1.2 p.1.2 p.2) BatchCode O := by
  have args : ComputableInPolyTime (fun p : Batch × List Key => (p.1.1,p.2)) (encPair BatchCode Ks) TryCode :=
    (fst BatchCode Ks).fst'.prod (snd BatchCode Ks)
  have one : ComputableInPolyTime (fun p : Batch × List Key =>
    p.1.1.2.findSome? (fun r => trial p.1.1.1.1 p.1.1.1.2 (p.2,r))) (encPair BatchCode Ks) O :=
    (ComputableInPolyTime.comp (encMid := TryCode) try_poly args).of_enc_eq (fun _ => rfl)
  exact (search_poly (a := Ks) (b := Out) (c := BatchCode) (xs := fun p : Batch => p.2)
    (f := fun (p : Batch) s => p.1.2.findSome? (fun r => trial p.1.1.1 p.1.1.2 (s,r)))
    (snd (encPair D RatesCode) Ss) one).of_enc_eq (fun _ => rfl)

theorem discover_poly : ComputableInPolyTime (fun p : Subject => discover p.1 p.2) D O := by
  let bank := rates_poly.comp weights_poly
  let src := (id' (encIn := D)).prod bank
  let shortSet := (Sparse.short_poly 2).comp (snd W Ks)
  let small := ComputableInPolyTime.comp (encMid := BatchCode) first_poly (src.prod shortSet)
  let wide := ComputableInPolyTime.comp (encMid := BatchCode) first_poly (src.prod large_sides_poly)
  refine (optionElimWithInput (body := fun (_ : Subject) (hit : Recovered) => some hit)
    small wide ((optionSome Out).comp (snd D Out))).of_enc_eq ?_
  intro p
  cases h : first p.1 p.2 (Sparse.rates (Sparse.rateBank p.1 p.2)) (Sparse.short 2 p.2) <;> simp [discover,h]

#print axioms large_sides_poly
#print axioms discover_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
