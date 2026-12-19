import ResidualNAEQuadraticCliquePairBandEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev F := encPair I (encPair Ks Ks)
private abbrev O := encOption E

private theorem max_poly : ComputableInPolyTime (fun xs : List Nat => xs.foldl max 0) Ns N := by
  let x := fst (encPair Ns N) N
  let n := snd (encPair Ns N) N
  have step : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => max p.1.2 p.2)
      (encPair (encPair Ns N) N) N := binary_max' x.snd' n
  refine foldlWithInput_of_bounded_growth (encA := N) (encL := Ns) (encB := N)
    (list := id) (step := fun (_ : List Nat) acc v => max acc v) (const 0)
    ⟨id',step,inferInstance,inferInstance⟩ (growth := fun xs => (Ns xs).length) ⟨PolyBounded.self,?_⟩
  intro src acc v used
  have below : (N v).length ≤ (Ns src).length := length_le_encList_of_mem N used
  by_cases le : acc ≤ v
  · rw [max_eq_right le]; omega
  · rw [max_eq_left (Nat.le_of_not_ge le)]; omega

theorem scale_poly : ComputableInPolyTime scale Ws I := by
  let magnitudes := map (intBin_natAbs.comp (snd K I))
  exact intBin_natCast.comp (binary_div' (max_poly.comp magnitudes) (const 9))

theorem lock_candidates_poly :
    ComputableInPolyTime (fun p : Int × List Coupling => lockCandidates p.1 p.2) (encPair I Ws) Ks := by
  let D := encPair I Ws
  let lock := intBin_neg.comp (intBin_mul' (const 9) (fst D W).fst')
  let hit := beq (snd D W).snd' lock
  have keep := filterWithInput (test := fun (p : Int × List Coupling) r => r.2 == -(9*p.1))
    (snd I Ws) hit
  exact (map (fst K I)).comp keep

private theorem negative_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Key) =>
    negative p.1 p.2.1 p.2.2) (encPair Ws (encPair K K)) B := by
  let e := fst Ws (encPair K K)
  let ps := snd Ws (encPair K K)
  let key := ps.fst'.fst'.prod ps.snd'.fst'
  exact intBin_lt' (TwoClasses.lookup_poly.comp (e.prod key)) (const 0)

private theorem align_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Key) =>
    align p.1 p.2.1 p.2.2) (encPair Ws (encPair K K)) K := by
  let q := (snd Ws (encPair K K)).snd'
  exact negative_poly.ite (q.snd'.prod q.fst') q

private theorem infer_band_poly : ComputableInPolyTime (fun p : List Coupling × List Key =>
    inferBand p.1 p.2) (encPair Ws Ks) Ks := by
  let D := encPair Ws Ks
  let R := encPair D K
  let data := fst R K
  let q := snd R K
  let p := data.snd'
  let found := negative_poly.comp (data.fst'.fst'.prod (p.prod q))
  let off := bool_not.comp (beq p q)
  have any := anyWithInput (test := fun (p : (List Coupling × List Key) × Key) q =>
      (p.2 != q) && negative p.1.1 p.2 q) (fst D K).snd' (bool_and' off found)
  exact filterWithInput (snd Ws Ks) any

private abbrev Suggestion := Int × (List Coupling × (List Key × Key))
private abbrev Suggest := encPair I (encPair Ws (encPair Ks K))

theorem proposal_poly :
    ComputableInPolyTime (fun p : Int × (List Coupling × (List Key × Key)) =>
      proposal p.1 p.2.1 p.2.2.1 p.2.2.2) Suggest F := by
  let body := encPair Ws (encPair Ks K)
  let ctx := fst Suggest K
  let entry := snd Suggest K
  let data := (snd I body).comp ctx
  let pairsAndPivot := (snd Ws (encPair Ks K)).comp data
  let piv := (snd Ks K).comp pairsAndPivot
  let row := (fst Ws (encPair Ks K)).comp data
  let ps := (fst Ks K).comp ((snd Ws (encPair Ks K)).comp (snd I body))
  let step := align_poly.comp (row.prod (piv.prod entry))
  have one : ComputableInPolyTime (fun p : Suggestion × Key => align p.1.2.1 p.1.2.2.2 p.2)
      (encPair Suggest K) K := step.of_enc_eq (fun p => rfl)
  have oriented : ComputableInPolyTime (fun p : Suggestion => p.2.2.1.map (align p.2.1 p.2.2.2)) Suggest Ks :=
    mapWithInput (f := fun (p : Suggestion) q => align p.2.1 p.2.2.2 q) ps one
  let bs := infer_band_poly.comp (((fst Ws (encPair Ks K)).comp (snd I body)).prod oriented)
  exact (fst I body).prod (oriented.prod bs)

private theorem endpoints_poly : ComputableInPolyTime endpoints Ks Ns := by
  let code := id' (encIn := K)
  have one : ComputableInPolyTime (fun p : List Key × Key => [p.2.1,p.2.2]) (encPair Ks K) Ns :=
    (cons' code.fst' (cons' code.snd' (const (encOut := Ns) []))).comp (snd Ks K)
  exact flatMapWithInput (id' (encIn := Ks)) one

private theorem frame_check_poly : ComputableInPolyTime frameCheck F B := by
  let k := fst I (encPair Ks Ks)
  let data := snd I (encPair Ks Ks)
  let labels := endpoints_poly.comp data.fst'
  have compact := eraseDupsByWithInput (r := fun (_ : Frame) x y => x == y) labels
    (beq (fst (encPair F N) N).snd' (snd (encPair F N) N))
  let length := length_list_binary N
  let nd := beq (length.comp labels) (length.comp compact)
  let item := snd F K
  let bs := (fst F K).snd'.snd'
  have kept := filterWithInput (test := fun (f : Frame) p => f.2.2.contains p) data.fst' (contains bs item)
  let width := binary_le' ((length_list_binary K).comp kept) (const 8)
  exact bool_and' (bool_and' (intBin_lt' (const 0) k) nd) width

private theorem link_rows_poly : ComputableInPolyTime (fun p : Int × (Key × Key) =>
    linkRows p.1 p.2.1 p.2.2) (encPair I (encPair K K)) Ws := by
  let w := fst I (encPair K K)
  let neg := intBin_neg.comp w
  let ps := snd I (encPair K K)
  let a := ps.fst'.fst'
  let b := ps.fst'.snd'
  let c := ps.snd'.fst'
  let d := ps.snd'.snd'
  exact cons' ((edge_poly.comp (a.prod c)).prod w)
    (cons' ((edge_poly.comp (a.prod d)).prod neg)
      (cons' ((edge_poly.comp (b.prod c)).prod neg)
        (cons' ((edge_poly.comp (b.prod d)).prod w) (const []))))

private theorem scaffold_poly : ComputableInPolyTime (fun f : Frame => scaffold f.1 f.2.1 f.2.2) F Ws := by
  let k := fst I (encPair Ks Ks)
  let ps := (snd I (encPair Ks Ks)).fst'
  let field := encPair K K
  let a := snd F field
  let ctx := fst F field
  let bs := ctx.snd'.snd'
  let key := intBin_neg.comp ctx.fst'
  let test := bool_and' (contains bs a.fst') (contains bs a.snd')
  let w := test.ite key ctx.fst'
  have link : ComputableInPolyTime (fun p : Frame × (Key × Key) =>
      linkRows (bandWeight p.1.1 p.1.2.2 p.2.1 p.2.2) p.2.1 p.2.2) (encPair F field) Ws :=
    link_rows_poly.comp (w.prod a)
  have cross : ComputableInPolyTime (fun f : Frame => crossRows f.1 f.2.1 f.2.2) F Ws :=
    flatMapWithInput ((pairs_poly K).comp ps) link
  let atRow := snd F K
  let price := intBin_mul' (const (-9)) (fst F K).fst'
  have locked : ComputableInPolyTime (fun p : Frame × Key => uniformRow (-9*p.1.1) p.2)
      (encPair F K) W := (edge_poly.comp atRow).prod price
  have locks := mapWithInput (f := fun (f : Frame) p => uniformRow (-9*f.1) p) ps locked
  exact listAppend' locks cross

private theorem difference_rows_poly : ComputableInPolyTime (fun p : List Coupling × List Coupling =>
    differenceRows p.1 p.2) (encPair Ws Ws) Ws := by
  let negate := (fst K I).prod (intBin_neg.comp (snd K I))
  let rows := listAppend' (fst Ws Ws) ((map negate).comp (snd Ws Ws))
  exact (Recover.normalize_poly.comp ((const 0).prod rows)).snd'

private theorem keepers_poly : ComputableInPolyTime (fun p : List Key × List Coupling =>
    p.1.map (keeper p.2)) (encPair Ks Ws) Ns := by
  let C := encPair Ks Ws
  let ns := live_poly.comp (fst C K).snd'
  let pair := snd C K
  exact mapWithInput (f := fun (p : List Key × List Coupling) q => keeper p.2 q)
    (fst Ks Ws) ((contains ns pair.snd').ite pair.snd' pair.fst')

private theorem carriers_poly : ComputableInPolyTime (fun p : List Key × List Coupling =>
    carriersCheck p.1 p.2) (encPair Ks Ws) B := by
  let C := encPair Ks Ws
  let keep := keepers_poly.comp (fst C W)
  let ends := (snd C W).fst'
  exact allWithInput (test := fun (p : List Key × List Coupling) r =>
    ((p.1.map (keeper p.2)).contains r.1.1 && (p.1.map (keeper p.2)).contains r.1.2))
    (snd Ks Ws) (bool_and' (contains keep ends.fst') (contains keep ends.snd'))

theorem validate_poly : ComputableInPolyTime (fun p : Energy × Frame => validate p.1 p.2)
    (encPair E F) O := by
  let e := fst E F
  let f := snd E F
  let ps := f.snd'.fst'
  let stock := scaffold_poly.comp f
  let payload := difference_rows_poly.comp (e.snd'.prod stock)
  let rebuilt := Recover.normalize_poly.comp (e.fst'.prod (listAppend' stock payload))
  let equal := bool_and' (beq e.fst' rebuilt.fst') (ParityQuotient.fits_poly.comp (e.snd'.prod rebuilt.snd'))
  let covered := carriers_poly.comp (ps.prod payload)
  let count := intBin_natCast.comp ((length_list_binary K).comp ps)
  let credit := intBin_mul' (intBin_mul' (const 9) f.fst') count
  let out := (optionSome E).comp ((intBin_add' e.fst' credit).prod payload)
  exact (frame_check_poly.comp f).ite ((bool_and' covered equal).ite out (const none)) (const none)

theorem recover_poly : ComputableInPolyTime recover E O := by
  let e := Recover.normalize_poly
  let k := scale_poly.comp e.snd'
  let ps := lock_candidates_poly.comp (k.prod e.snd')
  let scr := fst E K
  let pivot := snd E K
  let f := proposal_poly.comp ((k.comp scr).prod
    ((e.snd'.comp scr).prod ((ps.comp scr).prod pivot)))
  exact findSome_poly (offer := fun e p =>
    validate (Budget.normalize e) (proposal (scale (Budget.normalize e).2)
      (Budget.normalize e).2 (lockCandidates (scale (Budget.normalize e).2) (Budget.normalize e).2) p))
    ps (validate_poly.comp ((e.comp scr).prod f))

theorem precondition_poly : ComputableInPolyTime precondition E E := by
  have h := optionElimWithInput (body := fun (_ : Energy) q => q) recover_poly
    (id' (encIn := E)) (snd E E)
  exact h.of_enc_eq (fun e => by cases hit : recover e <;> simp [precondition,hit])

#print axioms scale_poly
#print axioms recover_poly
#print axioms precondition_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
