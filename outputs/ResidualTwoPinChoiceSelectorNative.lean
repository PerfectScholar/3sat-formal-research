import ResidualTwoPinChoiceSelectorSolve

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.AutarkyProfile (dedup_poly)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents (combine_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := encPair N N
private abbrev PS := encList P
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev V := encList N
private abbrev VV := encList V
private abbrev C := encCNF
private abbrev CS := encList C
private abbrev LL := encPair L (encPair L L)
private abbrev K := encPair P LL
private abbrev G := encPair P K
private abbrev GS := encList G
private abbrev S := encPair P (encPair P P)
private abbrev D := encPair (encPair C S) (encPair V (encPair V V))
private abbrev BankEnc := encPair C GS
private abbrev Prep := encPair S GS
private abbrev In := encPair Prep R

private theorem pairNames_poly : ComputableInPolyTime pairNames P V :=
  cons' (fst N N) (cons' (snd N N) (const []))

private theorem pairs_poly : ComputableInPolyTime pairs S PS :=
  let tail := snd P (encPair P P)
  cons' (fst P (encPair P P)) (cons' tail.fst' (cons' tail.snd' (const [])))

theorem names_poly : ComputableInPolyTime names S V := by
  let tail := snd P (encPair P P)
  let a := pairNames_poly.comp (fst P (encPair P P))
  let b := pairNames_poly.comp tail.fst'
  let c := pairNames_poly.comp tail.snd'
  exact listAppend' (listAppend' a b) c

private theorem base_poly : ComputableInPolyTime (fun q : Selectors × Pins => base q.1 q.2)
    (encPair S R) V := by
  let I := encPair S R
  let key := (snd I N).prod (const (encOut := B) true)
  exact filterWithInput (test := fun (q : Selectors × Pins) (n : Nat) => q.2.contains (n,true))
    (names_poly.comp (fst S R)) (contains (fst I N).snd' key)

private theorem pairOn_poly : ComputableInPolyTime (fun q : List Nat × Pair => pairOn q.1 q.2)
    (encPair V P) B := by
  let ns := fst V P
  let p := snd V P
  exact bool_and' (contains ns p.fst') (contains ns p.snd')

private theorem viable_poly : ComputableInPolyTime (fun q : Selectors × List Nat => viable q.1 q.2)
    (encPair S V) B := by
  let I := encPair S V
  let lookup := pairOn_poly.comp ((fst I P).snd'.prod (snd I P))
  exact anyWithInput (test := fun (q : Selectors × List Nat) (p : Pair) => pairOn q.2 p)
    (pairs_poly.comp (fst S V)) lookup

private theorem obeys_poly : ComputableInPolyTime (fun q : (Selectors × Pins) × List Nat =>
    obeys q.1.1 q.1.2 q.2) (encPair (encPair S R) V) B := by
  let I := encPair (encPair S R) V
  let unit := snd I L
  let params := fst I L
  let selectors := names_poly.comp params.fst'.fst'
  let on := contains params.snd' unit.fst'
  let other := bool_not.comp (contains selectors unit.fst')
  let check := bool_or' other (beq on unit.snd')
  exact allWithInput (test := fun (q : (Selectors × Pins) × List Nat) (l : Literal Nat) =>
    !(names q.1.1).contains l.1 || (q.2.contains l.1 == l.2))
    (fst (encPair S R) V).snd' check

theorem choices_poly : ComputableInPolyTime (fun q : Selectors × Pins => choices q.1 q.2)
    (encPair S R) VV := by
  let I := encPair S R
  let J := encPair I V
  let forced := snd I V
  let active := viable_poly.comp ((fst I V).fst'.prod forced)
  let one := cons' forced (const [])
  let extend := listAppend' (fst J P).snd' (pairNames_poly.comp (snd J P))
  let each := mapWithInput (f := fun (q : (Selectors × Pins) × List Nat) p => q.2 ++ pairNames p)
    (pairs_poly.comp (fst I V).fst') extend
  let raw := (active.ite one each).comp ((id' (encIn := I)).prod base_poly)
  exact filterWithInput (test := fun (q : Selectors × Pins) live => obeys q.1 q.2 live) raw obeys_poly

private theorem separates_poly : ComputableInPolyTime (fun q : Selectors × List Gated =>
    separates q.1 q.2) Prep B := by
  let gs := snd S GS
  let touch := names_poly.comp (fst S GS)
  let row := (snd P K).snd'
  have sourceNames : ComputableInPolyTime sources GS C :=
    map (cons' row.fst' (cons' row.snd'.fst' (cons' row.snd'.snd' (const []))))
  let src := (CNF.computableInPolyTime_vars N).comp (sourceNames.comp gs)
  let sides := pairOn_poly.comp ((touch.comp (fst Prep G)).prod (snd Prep G).fst')
  let covers := allWithInput (test := fun (q : Selectors × List Gated) (g : Gated) => sidesIn q.1 g.1) gs sides
  have disjoint : ComputableInPolyTime (fun p : List Nat × List Nat => separated p.1 p.2)
      (encPair V V) B := by
    let test := contains (fst (encPair V V) N).snd' (snd (encPair V V) N)
    exact bool_not.comp (anyWithInput (test := fun p n => p.2.contains n) (fst V V) test)
  exact bool_and' covers (disjoint.comp (touch.prod src))

private theorem short_poly : ComputableInPolyTime (fun q : (Bool × Packet) × (Option Bool × Option Bool) =>
    short q.1.1 q.1.2 q.2.1 q.2.2) (encPair (encPair B K) (encPair O O)) C := by
  let I := encPair (encPair B K) (encPair O O)
  let on := (fst (encPair B K) (encPair O O)).fst'
  let source := (fst (encPair B K) (encPair O O)).snd'.snd'
  let tags := snd (encPair B K) (encPair O O)
  let ha := beq tags.fst' (const (some false))
  let hb := beq tags.fst' (const (some true))
  let ta := beq tags.snd' (const (some false))
  let tb := beq tags.snd' (const (some true))
  let first := cons' source.fst' (const [])
  let last := cons' source.snd'.fst' (cons' source.snd'.snd' (const []))
  let whole := cons' source.fst' last
  let one := fun {f} (h : ComputableInPolyTime f I R) => cons' h (const [])
  exact ha.ite (on.ite (const [[]]) (tb.ite (one last) (const [])))
    (tb.ite (one last) ((bool_or' on hb).ite (ta.ite (one first) (one whole)) (const [])))

private theorem fuse_poly : ComputableInPolyTime (fun q : (Prepared × Pins) × List Nat =>
    fuse q.1.1.1 q.1.1.2 q.1.2 q.2) (encPair In V) C := by
  let I := encPair In V
  let J := fst I G
  let gate := (snd I G).fst'
  let k := (snd I G).snd'
  let tags := k.fst'
  let on := pairOn_poly.comp (J.snd'.prod gate)
  let pins := J.fst'.snd'
  let head := lookup_poly.comp (pins.prod tags.fst')
  let tail := lookup_poly.comp (pins.prod tags.snd')
  let emit := short_poly.comp ((on.prod k).prod (head.prod tail))
  let output := flatMapWithInput (f := fun (q : (Prepared × Pins) × List Nat) g =>
    shortRows q.2 q.1.2 g) (fst In V).fst'.snd' emit
  let selector := names_poly.comp ((fst I L).fst'.fst'.fst')
  let remaining := bool_not.comp (contains selector (snd I L).fst')
  let pinned := filterWithInput (test := fun (q : (Prepared × Pins) × List Nat) (l : Literal Nat) =>
    !(names q.1.1.1).contains l.1) (fst In V).snd' remaining
  exact listAppend' (unitRows_poly.comp pinned) output

theorem tasks_poly : ComputableInPolyTime (fun q : Prepared × Pins => tasks q.1.1 q.1.2 q.2)
    In CS := by
  let select := choices_poly.comp ((fst Prep R).fst'.prod (snd Prep R))
  exact (dedup_poly C).comp (mapWithInput (f := fun (q : Prepared × Pins) live =>
    fuse q.1.1 q.1.2 q.2 live) select fuse_poly)

private theorem fromBank_poly : ComputableInPolyTime (fun q : Selectors × Bank => fromBank q.1 q.2)
    (encPair S BankEnc) (encOption Prep) := by
  let data := (fst S BankEnc).prod (snd S BankEnc).snd'
  exact (separates_poly.comp data).ite ((optionSome Prep).comp data) (const none)

theorem prepareLayout_poly : ComputableInPolyTime (fun q : CNF Nat × Layout => prepareLayout q.1 q.2)
    (encPair C D) (encOption Prep) := by
  let J := encPair C D
  let selectors := ((fst (encPair C S) (encPair V (encPair V V))).snd'.comp (fst J BankEnc).snd')
  let probe := fromBank_poly.comp (selectors.prod (snd J BankEnc))
  apply (optionElimWithInput (body := fun (q : CNF Nat × Layout) (bank : Bank) => fromBank q.2.1.2 bank)
    planLayout_poly (const none) probe).of_enc_eq
  rintro ⟨g,d⟩
  unfold prepareLayout
  cases planLayout g d <;> rfl

theorem prepare_poly : ComputableInPolyTime prepare C (encOption Prep) := by
  apply (optionElimWithInput (body := fun g d => prepareLayout g d)
    discover_poly (const none) prepareLayout_poly).of_enc_eq
  intro g
  unfold prepare
  cases discover g <;> rfl

theorem ask_poly : ComputableInPolyTime (fun q : Prepared × Pins => ask q.1 q.2) In O :=
  combine_poly.comp ((map decideSource_poly).comp tasks_poly)

theorem run_poly : ComputableInPolyTime run (encPair C R) O := by
  let Q := encPair C R
  let layout := prepare_poly.comp (fst C R)
  let answer := ask_poly.comp ((snd Q Prep).prod (fst Q Prep).snd')
  apply (optionElimWithInput (body := fun (q : CNF Nat × Pins) p => ask p q.2)
    layout (const none) answer).of_enc_eq
  intro q
  simp only [run,Function.comp_apply]
  cases prepare q.1 <;> rfl

theorem runBatch_poly : ComputableInPolyTime runBatch
    (encPair C (encList R)) (encOption (encList O)) := by
  let Q := encPair C (encList R)
  let J := encPair Q Prep
  let layout := prepare_poly.comp (fst C (encList R))
  let answer := ask_poly.comp ((fst J R).snd'.prod (snd J R))
  let many := mapWithInput (f := fun (q : (CNF Nat × List Pins) × Prepared) pin => ask q.2 pin)
    (fst Q Prep).snd' answer
  exact optionMapWithInput (f := fun (q : CNF Nat × List Pins) (p : Prepared) =>
    q.2.map (ask p)) layout many

theorem shortBits_poly : ComputableInPolyTime (fun q : (Bool × Packet) × (Option Bool × Option Bool) =>
    short q.1.1 q.1.2 q.2.1 q.2.2) (encPair (encPair B K) (encPair O O)) C := short_poly

theorem decideTasks_poly : ComputableInPolyTime solveTasks CS O :=
  combine_poly.comp (map decideSource_poly)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes
