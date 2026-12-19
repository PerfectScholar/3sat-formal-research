import ResidualProbeSharedSeedPairCoverTwoPortEntry
import ResidualProbeSharedSeedPairCoverPendantCreditNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (inner_poly need_poly ports_poly)
open Gadget (Slots)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev R := encPair Ns E
private abbrev Four := encPair N (encPair N E)
private abbrev Parts := encPair N (encPair N (encPair N (encPair N B)))
private abbrev P := encList (encPair Es (encPair Ns (encList (encPair N E))))
private abbrev M := encPair R (encPair Four Four)
private abbrev S := encPair W R
private abbrev OM := encOption M
private abbrev OW := encOption W
private abbrev OB := encOption B
private abbrev GP := encPair Es E
private abbrev Gp := encPair E (encPair Four Parts)

set_option maxHeartbeats 2200000

theorem code_poly : ComputableInPolyTime code Four Parts := by
  let a := fst N (encPair N E)
  let tail := snd N (encPair N E)
  let b := tail.fst'
  let c := tail.snd'.fst'
  let d := tail.snd'.snd'
  let sum := binary_add' b c
  let diagonal := binary_add' d a
  let series := (binary_sub' sum d).prod ((binary_sub' b a).prod
    ((binary_sub' c a).prod ((binary_sub' diagonal sum).prod (const (encOut := B) true))))
  let parallel := a.prod ((binary_sub' d c).prod
    ((binary_sub' d b).prod ((binary_sub' sum diagonal).prod (const (encOut := B) false))))
  exact ((binary_le' sum diagonal).ite series parallel).of_enc_eq (fun t => by simp [code])

theorem gadget_edges_poly : ComputableInPolyTime
    (fun z : Ports × Slots × Pieces => Gadget.edges z.1.1 z.1.2 z.2.1 z.2.2) Gp Es := by
  let uv := fst E (encPair Four Parts)
  let data := snd E (encPair Four Parts)
  let slots := data.fst'
  let first := uv.fst'.prod slots.fst'
  let second := uv.snd'.prod slots.snd'.fst'
  let u := uv.fst'.prod slots.snd'.snd'.fst'
  let v := uv.snd'.prod slots.snd'.snd'.fst'
  let bridge := slots.snd'.snd'.fst'.prod slots.snd'.snd'.snd'
  let endEdge := uv.snd'.prod slots.snd'.snd'.snd'
  let series := cons' u (cons' bridge (cons' endEdge (const ([] : Edges))))
  let parallel := cons' u (cons' v (const ([] : Edges)))
  exact cons' first (cons' second (data.snd'.snd'.snd'.snd'.snd'.ite series parallel))

theorem gadget_store_poly : ComputableInPolyTime
    (fun z : Edges × Slots × Pieces => Gadget.store z.1 z.2.1 z.2.2)
    (encPair Es (encPair Four Parts)) Es := by
  let data := snd Es (encPair Four Parts)
  let s := data.fst'
  let p := data.snd'
  let a := s.fst'.prod p.snd'.fst'
  let b := s.snd'.fst'.prod p.snd'.snd'.fst'
  let c := s.snd'.snd'.fst'.prod p.snd'.snd'.snd'.fst'
  let d := s.snd'.snd'.snd'.prod p.snd'.snd'.snd'.fst'
  exact cons' a (cons' b (cons' c (cons' d (fst Es (encPair Four Parts)))))

theorem slots_poly : ComputableInPolyTime slotNames Ns Four := by
  let pick (i : Nat) := listGetDWithInput (id' (encIn := Ns)) (const (encOut := encUnary) i) (0 : Nat)
  exact ((pick 0).prod ((pick 1).prod ((pick 2).prod (pick 3)))).of_enc_eq
    (fun _ => by simp [slotNames,List.getD_eq_getElem?_getD])

attribute [local irreducible] code Gadget.edges Gadget.store slotNames PendantCredit.conditionedPrice
  RookNestedCut.compile

theorem quote_poly : ComputableInPolyTime
    (fun z : (WeightedQuery × List Nat × Ports) × RookNestedCut.Plan =>
      quote z.1.1 z.1.2.2 z.1.2.1 z.2) (encPair S P) M := by
  let ctx := fst S P
  let w := ctx.fst'.fst'.snd'
  let data := ctx.snd'
  let innerGraph := ctx.fst'.fst'.fst'.prod data.fst'
  let left := need_poly.comp (innerGraph.prod data.snd'.fst')
  let right := need_poly.comp (innerGraph.prod data.snd'.snd')
  let plan := snd S P
  let base := PendantCredit.conditioned_price_poly.comp (plan.prod (w.prod (const ([] : List Nat))))
  let onlyLeft := PendantCredit.conditioned_price_poly.comp (plan.prod (w.prod left))
  let onlyRight := PendantCredit.conditioned_price_poly.comp (plan.prod (w.prod right))
  let both := PendantCredit.conditioned_price_poly.comp (plan.prod (w.prod (listAppend' left right)))
  let all := data.prod ((slots_poly.comp data.fst').prod (base.prod (onlyLeft.prod (onlyRight.prod both))))
  exact all.of_enc_eq (fun z => by simp [quote,fromPlan,pins])

attribute [local irreducible] quote

theorem summarize_poly : ComputableInPolyTime
    (fun z : WeightedQuery × List Nat × Ports => summarize z.1 z.2.2 z.2.1) S OM := by
  let data := snd W R
  let xs := data.fst'
  let uv := data.snd'
  let graphRegion := (fst W R).fst'.fst'.prod xs
  let expected := cons' uv.fst' (cons' uv.snd' (const ([] : List Nat)))
  let boundary := beq (ports_poly.comp graphRegion) expected
  let size := unary_lt' (const 4) ((length_list N).comp xs)
  let unique := beq xs ((AutarkyProfile.dedup_poly N).comp xs)
  let available := RookNestedCut.compile_poly.comp (inner_poly.comp graphRegion)
  have ready := optionMapWithInput (f := fun (z : WeightedQuery × List Nat × Ports) ps =>
    quote z.1 z.2.2 z.2.1 ps) available quote_poly
  exact (bool_and' (bool_and' boundary size) unique).ite ready (const none)

attribute [local irreducible] CoverAdditive.parts summarize

theorem regions_poly : ComputableInPolyTime (fun z : Edges × Ports => regions z.1 z.2)
    GP (encList Ns) := by
  let uv := (fst GP N).snd'
  let x := snd GP N
  let left := bool_not.comp (beq x uv.fst')
  let right := bool_not.comp (beq x uv.snd')
  have active : ComputableInPolyTime
      (fun z : Edges × Ports => (vertices z.1).filter fun x => (x != z.2.1) && (x != z.2.2)) GP Ns :=
    filterWithInput (test := fun (z : Edges × Ports) x => (x != z.2.1) && (x != z.2.2))
      (vertices_poly.comp (fst Es E)) (bool_and' left right)
  exact (CoverAdditive.parts_poly.comp ((fst Es E).prod active)).of_enc_eq (fun _ => rfl)

theorem at_ports_poly : ComputableInPolyTime (fun z : WeightedQuery × Ports => atPorts z.1 z.2)
    (encPair W E) OM := by
  let data := encPair W E
  let p := fst data Ns
  let region := snd data Ns
  let candidates := regions_poly.comp ((fst W E).fst'.fst'.prod (snd W E))
  exact CoverEliminate.Order.Blocks.findSome_poly
    (offer := fun (z : WeightedQuery × Ports) xs => summarize z.1 z.2 xs)
    candidates (summarize_poly.comp (p.fst'.prod (region.prod p.snd')))

theorem at_left_poly : ComputableInPolyTime (fun z : WeightedQuery × Nat => atLeft z.1 z.2)
    (encPair W N) OM := by
  let data := encPair W N
  let p := fst data N
  let v := snd data N
  let candidates := vertices_poly.comp (fst W N).fst'.fst'
  exact CoverEliminate.Order.Blocks.findSome_poly
    (offer := fun (z : WeightedQuery × Nat) v => atPorts z.1 (z.2,v))
    candidates (at_ports_poly.comp (p.fst'.prod (p.snd'.prod v)))

theorem discover_poly : ComputableInPolyTime discover W OM :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := atLeft)
    (vertices_poly.comp (fst (encPair Es Es) N).fst') at_left_poly

theorem contract_poly : ComputableInPolyTime
    (fun z : WeightedQuery × Offer => contract z.1 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2.1 z.2.2.2)
    (encPair W M) W := by
  let q := fst W M
  let data := snd W M
  let names := data.snd'.fst'
  let p := code_poly.comp data.snd'.snd'
  let cut := Components.drop_poly.comp (q.fst'.fst'.prod data.fst'.fst')
  let links := gadget_edges_poly.comp (data.fst'.snd'.prod (names.prod p))
  let weights := gadget_store_poly.comp (q.fst'.snd'.prod (names.prod p))
  exact ((listAppend' cut links).prod weights).prod (binary_sub' q.snd' p.fst')

attribute [local irreducible] contract

theorem commit_poly : ComputableInPolyTime (fun z : WeightedQuery × Offer => commit z.1 z.2)
    (encPair W M) OW := by
  let base := (code_poly.comp (snd W M).snd'.snd').fst'
  have proceed := (binary_le' base (fst W M).snd').ite
    ((optionSome W).comp contract_poly) (const none)
  exact proceed.of_enc_eq (fun z => by simp [commit])

attribute [local irreducible] discover commit

theorem reduce_poly : ComputableInPolyTime reduce W OW :=
  optionElimWithInput (body := commit) discover_poly (optionSome W) commit_poly

attribute [local irreducible] reduce PendantCredit.solve

theorem solve_poly : ComputableInPolyTime solve W OB :=
  optionElimWithInput (body := fun (_ : WeightedQuery) rest => PendantCredit.solve rest)
    reduce_poly (const (some false)) (PendantCredit.solve_poly.comp (snd W W))

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => PendantCredit.portfolio k cap width q)

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (h : portfolio k cap width q = some b) : b = true ↔ weightedWithin q := by
  cases new : solve q with
  | none => exact PendantCredit.portfolio_exact (by simpa [portfolio,new] using h)
  | some v =>
    have eq : v = b := by simpa [portfolio,new] using h
    exact eq ▸ solve_exact new

theorem portfolio_preserves {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (old : PendantCredit.portfolio k cap width q = some b) : portfolio k cap width q = some b := by
  cases new : solve q with
  | none => simpa [portfolio,new] using old
  | some v =>
    have eq := Bool.eq_iff_iff.mpr ((solve_exact new).trans (PendantCredit.portfolio_exact old).symm)
    simp [portfolio,new,eq]

attribute [local irreducible] solve PendantCredit.portfolio

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W OB := by
  have combined := optionElimWithInput (body := fun (_ : WeightedQuery) v => some v) solve_poly
    (PendantCredit.portfolio_poly k cap width) ((optionSome B).comp (snd W B))
  exact combined.of_enc_eq (fun q => by cases h : solve q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices
