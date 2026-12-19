import ResidualTwoPinChoiceGuardedContractionBank

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery (sameClauses_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := encPair N N
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev LL := encPair L (encPair L L)
private abbrev K := encPair P LL
private abbrev G := encPair P K
private abbrev GS := encList G
private abbrev Args := encPair C GS
private abbrev Query := encPair C R
private abbrev S := encPair P (encPair P P)
private abbrev D := encPair (encPair C S) (encPair V (encPair V V))
private abbrev Jobs := encPair C (encPair C C)

theorem lookup_poly : ComputableInPolyTime (fun p : Pins × Nat => lookup p.1 p.2) (encPair R N) O := by
  let X := encPair R N
  let target := (fst X L).snd'
  let key := (snd X L).fst'
  let found := findWithInput (test := fun (p : Pins × Nat) l => l.1 == p.2)
    (fst R N) (beq key target)
  exact optionMapWithInput (f := fun (_ : Pins × Nat) (l : Literal Nat) => l.2) found (snd X L).snd'

theorem unitRows_poly : ComputableInPolyTime unitRows R C :=
  map (cons' (id' (encIn := L)) (const []))

private theorem guard_poly : ComputableInPolyTime guard P R := by
  let off := const (encIn := P) (encOut := B) false
  exact cons' ((fst N N).prod off) (cons' ((snd N N).prod off) (const []))

private theorem clause_poly : ComputableInPolyTime clause K R := by
  let row := snd P LL
  exact cons' row.fst' (cons' row.snd'.fst' (cons' row.snd'.snd' (const [])))

private theorem suffix_poly : ComputableInPolyTime suffix K R := by
  let row := (snd P LL).snd'
  exact cons' row.fst' (cons' row.snd' (const []))

private theorem visibleRow_poly : ComputableInPolyTime visibleRow G R :=
  listAppend' (guard_poly.comp (fst P K)) (clause_poly.comp (snd P K))

private theorem fullRows_poly : ComputableInPolyTime fullRows G C := by
  let sel := fst P K
  let tags := (snd P K).fst'
  let row := (snd P K).snd'
  let off := const (encIn := G) (encOut := B) false
  let on := const (encIn := G) (encOut := B) true
  let top := cons' (sel.fst'.prod off) (cons' (sel.snd'.prod off) (cons' (tags.fst'.prod on) (const [])))
  let mid := cons' (tags.fst'.prod off) (cons' row.fst' (cons' (tags.snd'.prod on) (const [])))
  let bot := cons' (tags.snd'.prod off) (suffix_poly.comp (snd P K))
  exact cons' top (cons' mid (cons' bot (const [])))

private theorem emit_poly : ComputableInPolyTime (fun q : Gated × (Option Bool × Option Bool) =>
    emit q.1 q.2.1 q.2.2) (encPair G (encPair O O)) C := by
  let x := fst G (encPair O O)
  let tags := snd G (encPair O O)
  let ha := beq tags.fst' (const (some false))
  let hb := beq tags.fst' (const (some true))
  let ta := beq tags.snd' (const (some false))
  let tb := beq tags.snd' (const (some true))
  let guardRow := guard_poly.comp x.fst'
  let tail := suffix_poly.comp x.snd'
  let first := cons' x.snd'.snd'.fst' (const [])
  let full := clause_poly.comp x.snd'
  let one := fun {f} (h : ComputableInPolyTime f (encPair G (encPair O O)) R) => cons' h (const [])
  exact ha.ite (tb.ite (cons' guardRow (one tail)) (one guardRow))
    (tb.ite (one tail) (ta.ite (hb.ite (one first) (one (listAppend' guardRow first)))
      (hb.ite (one full) (one (listAppend' guardRow full)))))

private theorem hiddenHead_poly : ComputableInPolyTime hiddenHead G N := (snd P K).fst'.fst'

private theorem hiddenTail_poly : ComputableInPolyTime hiddenTail G N := (snd P K).fst'.snd'

theorem clean_poly : ComputableInPolyTime (fun p : CNF Nat × List Gated => clean p.1 p.2) Args B := by
  let gs := snd C GS
  let heads := (map hiddenHead_poly).comp gs
  let tails := (map hiddenTail_poly).comp gs
  let body := listAppend' (fst C GS) ((map visibleRow_poly).comp gs)
  let vars := (CNF.computableInPolyTime_vars N).comp body
  have apart : ComputableInPolyTime (fun p : List Nat × List Nat => separated p.1 p.2) (encPair V V) B := by
    let test := contains (fst (encPair V V) N).snd' (snd (encPair V V) N)
    exact bool_not.comp (anyWithInput (test := fun p n => p.2.contains n) (fst V V) test)
  exact bool_and' (decide_nodup heads) (bool_and' (decide_nodup tails)
    (bool_and' (apart.comp (heads.prod tails)) (apart.comp ((listAppend' heads tails).prod vars))))

theorem original_poly : ComputableInPolyTime (fun p : CNF Nat × List Gated => original p.1 p.2)
    Args C := by
  let rows := flatMapWithInput (f := fun (_ : CNF Nat × List Gated) g => fullRows g)
    (snd C GS) (fullRows_poly.comp (snd Args G))
  exact listAppend' (fst C GS) rows

theorem contract_poly : ComputableInPolyTime (fun p : (CNF Nat × List Gated) × Pins =>
    contract p.1.1 p.1.2 p.2) (encPair Args R) C := by
  let X := encPair Args R
  let p := fst X G
  let g := snd X G
  let h := lookup_poly.comp (p.snd'.prod (hiddenHead_poly.comp g))
  let t := lookup_poly.comp (p.snd'.prod (hiddenTail_poly.comp g))
  let emitRow := emit_poly.comp (g.prod (h.prod t))
  let bank := flatMapWithInput (f := fun (p : (CNF Nat × List Gated) × Pins) g =>
    projectedRows p.2 g) (fst Args R).snd' emitRow
  exact listAppend' (listAppend' (fst Args R).fst' (unitRows_poly.comp (snd Args R))) bank

theorem readRegion_poly : ComputableInPolyTime readRegion (encPair P C) GS := by
  let X := encPair P C
  exact mapWithInput (f := fun p k => (p.1,k)) readPackets_poly ((fst X K).fst'.prod (snd X K))

theorem readBank_poly : ComputableInPolyTime readBank D GS := by
  let context := ((fst (encPair C S) (encPair V (encPair V V))).snd').prod
    CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.subproblems_poly
  let sels := fst S Jobs
  let jobs := snd S Jobs
  let a := readRegion_poly.comp (sels.fst'.prod jobs.fst')
  let b := readRegion_poly.comp (sels.snd'.fst'.prod jobs.snd'.fst')
  let c := readRegion_poly.comp (sels.snd'.snd'.prod jobs.snd'.snd')
  exact (listAppend' (listAppend' a b) c).comp context

private theorem check_poly : ComputableInPolyTime (fun p : CNF Nat × (CNF Nat × List Gated) =>
    check p.1 p.2.1 p.2.2) (encPair C Args) B := by
  let ctx := snd C Args
  let reconstructed := original_poly.comp ctx
  exact bool_and' (clean_poly.comp ctx) (sameClauses_poly.comp ((fst C Args).prod reconstructed))

theorem planLayout_poly : ComputableInPolyTime (fun p : CNF Nat × Layout =>
    planLayout p.1 p.2) (encPair C D) (encOption Args) := by
  let good := check_poly
  let code := (optionSome Args).comp (snd C Args)
  let d := snd C D
  let selectors := (fst (encPair C S) (encPair V (encPair V V))).snd'.comp d
  let steps := (switchesOf_poly.comp selectors).prod (readBank_poly.comp d)
  exact (good.ite code (const none)).comp ((fst C D).prod steps)

theorem plan_poly : ComputableInPolyTime plan C (encOption Args) := by
  apply (optionElimWithInput (body := fun g d => planLayout g d)
    discover_poly (const none) planLayout_poly).of_enc_eq
  intro g
  unfold plan
  cases discover g <;> rfl

theorem prepare_poly : ComputableInPolyTime prepare Query (encOption C) :=
  optionMapWithInput (f := fun (q : CNF Nat × Pins) (bank : Bank) => contract bank.1 bank.2 q.2)
    (plan_poly.comp (fst C R)) (contract_poly.comp ((snd Query Args).prod (fst Query Args).snd'))

theorem solveQuery_poly : ComputableInPolyTime solveQuery Query O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat × Pins) r => decideSource r)
    prepare_poly (const none) (decideSource_poly.comp (snd Query C))).of_enc_eq
  intro q
  unfold solveQuery
  cases prepare q <;> rfl

theorem solveBatch_poly : ComputableInPolyTime solveBatch
    (encPair C (encList R)) (encOption (encList O)) := by
  let q := encPair C (encList R)
  let x := encPair q Args
  let read := plan_poly.comp (fst C (encList R))
  let one := contract_poly.comp ((fst x R).snd'.prod (snd x R))
  let asks := mapWithInput (f := fun (p : (CNF Nat × List Pins) × Bank) pins =>
    decideSource (contract p.2.1 p.2.2 pins)) (fst q Args).snd' (decideSource_poly.comp one)
  exact optionMapWithInput (f := fun p bank => p.2.map fun pins =>
    decideSource (contract bank.1 bank.2 pins)) read asks

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction
