import ResidualNAEQuadraticCliqueSymmetricPairEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DensePairs.SoftLock.PairBand (endpoints)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2600000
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
private abbrev O := encOption E
private abbrev Q := encPair K K
private abbrev M := encPair K N
private abbrev C := encPair Ws Ks
private abbrev X := List Coupling × List Key
private abbrev A := encPair E Ks

private theorem endpoints_poly : ComputableInPolyTime endpoints Ks Ns := by
  let p := snd Ks K
  exact flatMapWithInput (f := fun (_ : List Key) p => [p.1,p.2]) id'
    (cons' p.fst' (cons' p.snd' (const [])))

theorem roster_poly : ComputableInPolyTime rosterCheck Ks B := by
  let vs := endpoints_poly
  let ctx := fst (encPair Ks N) N
  let distinct := eraseDupsByWithInput (r := fun (_ : List Key) u v => u == v) vs
    (beq ctx.snd' (snd (encPair Ks N) N))
  let n := length_list_binary N
  let nonempty := binary_lt' (const 0) (length_list_binary K)
  exact (bool_and' nonempty (beq (n.comp distinct) (n.comp vs))).of_enc_eq
    (fun ps => by cases ps <;> rfl)

theorem singletons_poly : ComputableInPolyTime (fun p : X => singletons p.1 p.2) C Ns := by
  let ends := endpoints_poly.comp (fst C N).snd'
  exact filterWithInput (test := fun (p : X) v => !(endpoints p.2).contains v)
    (live_poly.comp (fst Ws Ks)) (bool_not.comp (contains ends (snd C N)))

private theorem singleton_rows_poly : ComputableInPolyTime (fun p : X => singletonRows p.1 p.2) C Ws := by
  let ends := endpoints_poly.comp (fst C W).snd'
  let r := (snd C W).fst'
  have absent := bool_and' (bool_not.comp (contains ends r.fst')) (bool_not.comp (contains ends r.snd'))
  exact filterWithInput (test := fun (p : X) (r : Coupling) =>
    !(endpoints p.2).contains r.1.1 && !(endpoints p.2).contains r.1.2) (fst Ws Ks) absent

private theorem mixed_links_poly : ComputableInPolyTime (fun p : X => mixedLinks p.1 p.2) C (encList M) := by
  let ns := singletons_poly.comp (fst C K)
  let p := (fst (encPair C K) N).snd'
  have attach : ComputableInPolyTime (fun t : X × Key => (singletons t.1.1 t.1.2).map (t.2,·))
      (encPair C K) (encList M) :=
    mapWithInput (f := fun (t : X × Key) v => (t.2,v)) ns (p.prod (snd (encPair C K) N))
  exact flatMapWithInput (f := fun (p : X) q => (singletons p.1 p.2).map (q,·))
    (snd Ws Ks) attach

theorem lock_poly : ComputableInPolyTime (fun p : List Coupling × Key => lock p.1 p.2)
    (encPair Ws K) I := TwoClasses.lookup_poly

theorem parallel_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Key) =>
    parallel p.1 p.2.1 p.2.2) (encPair Ws Q) I := by
  let pq := snd Ws Q
  exact TwoClasses.lookup_poly.comp ((fst Ws Q).prod (pq.fst'.fst'.prod pq.snd'.fst'))

theorem crossed_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Key) =>
    crossed p.1 p.2.1 p.2.2) (encPair Ws Q) I := by
  let pq := snd Ws Q
  exact TwoClasses.lookup_poly.comp ((fst Ws Q).prod (pq.fst'.fst'.prod pq.snd'.snd'))

private theorem mixed_weight_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Nat) =>
    TwoClasses.lookupWeight p.1 p.2.1.1 p.2.2) (encPair Ws M) I := by
  let pv := snd Ws M
  exact TwoClasses.lookup_poly.comp ((fst Ws M).prod (pv.fst'.fst'.prod pv.snd'))

private theorem block_rows_poly : ComputableInPolyTime (fun p : (Int × Int) × (Key × Key) =>
    blockRows p.1.1 p.1.2 p.2.1 p.2.2) (encPair (encPair I I) Q) Ws := by
  let weights := fst (encPair I I) Q
  let keys := snd (encPair I I) Q
  let a := keys.fst'.fst'
  let b := keys.fst'.snd'
  let c := keys.snd'.fst'
  let d := keys.snd'.snd'
  exact cons' ((edge_poly.comp (a.prod c)).prod weights.fst')
    (cons' ((edge_poly.comp (a.prod d)).prod weights.snd')
      (cons' ((edge_poly.comp (b.prod c)).prod weights.snd')
        (cons' ((edge_poly.comp (b.prod d)).prod weights.fst') (const []))))

private theorem mixed_rows_poly : ComputableInPolyTime (fun p : Int × (Key × Nat) =>
    mixedRows p.1 p.2.1 p.2.2) (encPair I M) Ws := by
  let w := fst I M
  let q := snd I M
  exact cons' ((edge_poly.comp (q.fst'.fst'.prod q.snd')).prod w)
    (cons' ((edge_poly.comp (q.fst'.snd'.prod q.snd')).prod w) (const []))

private theorem template_poly : ComputableInPolyTime (fun p : X => template p.1 p.2) C Ws := by
  let rq := (fst C Q).fst'.prod (snd C Q)
  let rm := (fst C M).fst'.prod (snd C M)
  let rk := (fst C K).fst'.prod (snd C K)
  let locked := (edge_poly.comp (snd C K)).prod (lock_poly.comp rk)
  have internal := mapWithInput (f := fun (p : X) q => uniformRow (lock p.1 q) q) (snd Ws Ks) locked
  let cross := block_rows_poly.comp
    (((parallel_poly.comp rq).prod (crossed_poly.comp rq)).prod (snd C Q))
  have blocks := flatMapWithInput (f := fun (p : X) (pq : Key × Key) =>
    blockRows (parallel p.1 pq.1 pq.2) (crossed p.1 pq.1 pq.2) pq.1 pq.2)
    ((pairs_poly K).comp (snd Ws Ks)) cross
  let emit := mixed_rows_poly.comp ((mixed_weight_poly.comp rm).prod (snd C M))
  have mixed := flatMapWithInput (f := fun (p : X) (pv : Key × Nat) =>
    mixedRows (TwoClasses.lookupWeight p.1 pv.1.1 pv.2) pv.1 pv.2)
    mixed_links_poly emit
  exact listAppend' (listAppend' (listAppend' internal blocks) mixed) singleton_rows_poly

private theorem compressed_poly : ComputableInPolyTime (fun p : X => compressed p.1 p.2) C Ws := by
  let rq := (fst C Q).fst'.prod (snd C Q)
  let k := snd C Q
  let weight := intBin_mul' (const 2) (intBin_add' (parallel_poly.comp rq) (crossed_poly.comp rq))
  let pair := (edge_poly.comp (k.fst'.fst'.prod k.snd'.fst')).prod weight
  have blocks := mapWithInput (f := fun (p : X) (pq : Key × Key) =>
    uniformRow (2*(parallel p.1 pq.1 pq.2+crossed p.1 pq.1 pq.2)) (pq.1.1,pq.2.1))
    ((pairs_poly K).comp (snd Ws Ks)) pair
  let m := snd C M
  let rm := (fst C M).fst'.prod m
  let link := (edge_poly.comp (m.fst'.fst'.prod m.snd')).prod
    (intBin_mul' (const 2) (mixed_weight_poly.comp rm))
  have mixed := mapWithInput (f := fun (p : X) (pv : Key × Nat) =>
    uniformRow (2*TwoClasses.lookupWeight p.1 pv.1.1 pv.2) (pv.1.1,pv.2)) mixed_links_poly link
  exact listAppend' (listAppend' blocks mixed) singleton_rows_poly

private theorem constant_poly : ComputableInPolyTime (fun p : X => constant p.1 p.2) C I := by
  let f := lock_poly.comp ((fst C K).fst'.prod (snd C K))
  exact intBin_sum.comp (mapWithInput (f := fun (p : X) q => lock p.1 q) (snd Ws Ks) f)

private theorem debits_poly : ComputableInPolyTime (fun p : X => debits p.1 p.2)
    C (encList (encPair K I)) := by
  let q := snd C Q
  let rq := (fst C Q).fst'.prod q
  let ab := intBin_sub' (parallel_poly.comp rq) (crossed_poly.comp rq)
  let charge := intBin_natCast.comp (intBin_natAbs.comp ab)
  let step := cons' (q.fst'.prod charge) (cons' (q.snd'.prod charge) (const []))
  exact flatMapWithInput (f := fun (p : X) (pq : Key × Key) =>
    [(pq.1,magnitude (bias p.1 pq.1 pq.2)),(pq.2,magnitude (bias p.1 pq.1 pq.2))])
    ((pairs_poly K).comp (snd Ws Ks)) step

private theorem degree_poly : ComputableInPolyTime (fun p : List (Key × Int) × Key => degree p.1 p.2)
    (encPair Ws K) I := by
  let key := snd Ws K
  let t := snd (encPair Ws K) W
  let same := beq t.fst' (key.comp (fst (encPair Ws K) W))
  exact intBin_sum.comp (mapWithInput (f := fun (p : List (Key × Int) × Key) (t : Key × Int) =>
    if t.1 == p.2 then t.2 else 0) (fst Ws K) (same.ite t.snd' (const 0)))

private theorem load_poly : ComputableInPolyTime (fun p : X => loadCheck p.1 p.2) C B := by
  let ctx := fst C K
  let q := snd C K
  let load := degree_poly.comp ((debits_poly.comp ctx).prod q)
  let price := lock_poly.comp (ctx.fst'.prod q)
  exact allWithInput (test := fun (p : X) q => decide (degree (debits p.1 p.2) q ≤ -2*lock p.1 q))
    (snd Ws Ks) (intBin_le' load (intBin_mul' (const (-2)) price))

theorem validate_with_poly {check : List Coupling → List Key → Bool}
    (check_poly : ComputableInPolyTime (fun p : X => check p.1 p.2) C B) :
    ComputableInPolyTime (fun p : Energy × List Key => validateWith check p.1 p.2) A O := by
  let e := fst E Ks
  let ps := snd E Ks
  let c := e.snd'.prod ps
  let restored := Recover.normalize_poly.comp (e.fst'.prod (template_poly.comp c))
  let rows := ParityQuotient.fits_poly.comp (e.snd'.prod restored.snd')
  let matchRows := bool_and' (beq e.fst' restored.fst') rows
  let guard := bool_and' (bool_and' (roster_poly.comp ps) (check_poly.comp c)) matchRows
  let shift := intBin_sub' e.fst' (constant_poly.comp c)
  let out := Recover.normalize_poly.comp (shift.prod (compressed_poly.comp c))
  exact guard.ite ((optionSome E).comp out) (const none)

theorem validate_poly : ComputableInPolyTime (fun p : Energy × List Key => validate p.1 p.2) A O :=
  validate_with_poly load_poly

private theorem matching_poly : ComputableInPolyTime (fun p : List Coupling × Int => matching p.1 p.2)
    (encPair Ws I) Ks := by
  let c := encPair Ws I
  let same := beq (snd c W).snd' (fst c W).snd'
  exact (map (fst K I)).comp (filterWithInput (test := fun (p : List Coupling × Int) (r : Coupling) => r.2 == p.2)
    (fst Ws I) same)

private theorem prices_poly : ComputableInPolyTime prices Ws (encList I) := by
  let negative := intBin_lt' (snd Ws W).snd' (const 0)
  let filtered := filterWithInput (test := fun (_ : List Coupling) (r : Coupling) => decide (r.2 < 0))
    (id' (encIn := Ws)) negative
  let weights := (map (snd K I)).comp filtered
  exact eraseDupsByWithInput (r := fun (_ : List Coupling) a b => a == b) weights
    (beq (fst (encPair Ws I) I).snd' (snd (encPair Ws I) I))

theorem recognize_with_poly {check : List Coupling → List Key → Bool}
    (check_poly : ComputableInPolyTime (fun p : X => check p.1 p.2) C B) :
    ComputableInPolyTime (recognizeWith check) E O := by
  let c := Recover.normalize_poly
  let candidate := snd E I
  let input := c.comp (fst E I)
  let ps := matching_poly.comp (input.snd'.prod candidate)
  exact findSome_poly (offer := fun e w =>
    validateWith check (Budget.normalize e) (matching (Budget.normalize e).2 w))
    (prices_poly.comp c.snd') ((validate_with_poly check_poly).comp (input.prod ps))

theorem recognize_poly : ComputableInPolyTime recognize E O := recognize_with_poly load_poly

theorem retract_poly : ComputableInPolyTime retract E E := by
  have route := optionElimWithInput (body := fun (_ : Energy) q => q) recognize_poly
    (id' (encIn := E)) (snd E E)
  exact route.of_enc_eq (fun e => by cases hit : recognize e <;> simp [retract,hit])

#print axioms validate_poly
#print axioms recognize_poly
#print axioms retract_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
