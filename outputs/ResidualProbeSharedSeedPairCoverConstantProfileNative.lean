import ResidualProbeSharedSeedPairCoverConstantProfile
import ResidualProbeSharedSeedPairCoverDemandUnionsNative
import ResidualProbeSharedSeedPairPendantNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ConstantProfile

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (inner_poly allNeed_poly)
open CoverFrontier (Choice PricedChoices)
open DemandUnions (Names States)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ms := encList Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev R := encPair W Ns
private abbrev G := encPair Es Ns
private abbrev P := encList (encPair Es (encPair Ns (encList (encPair N E))))
private abbrev C := encPair Ns N
private abbrev Cs := encList C
private abbrev Q := encPair N Cs
private abbrev OQ := encOption Q
private abbrev OW := encOption W
private abbrev OB := encOption B
private abbrev S := encPair R (encPair P E)
private abbrev Ask := encPair S Ns
private abbrev Batch := encPair S Ms

set_option maxHeartbeats 2300000

theorem free_poly : ComputableInPolyTime (fun z : Edges × Names => freeNames z.1 z.2) G Ns := by
  let ctx := fst G N
  let key := snd G N
  let read := WeightedTwins.readWeight_poly.comp (ctx.fst'.prod key)
  exact filterWithInput (test := fun (z : Edges × Names) x => TwinQuotient.readWeight z.1 x == 0)
    (snd Es Ns) (beq read (const 0))

theorem zero_test_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => zeroTest z.1 z.2) R B := by
  let q := fst W Ns
  let scope := snd W Ns
  let free := free_poly.comp (q.fst'.snd'.prod scope)
  let packed := (q.fst'.fst'.prod scope).prod free
  let region := fst G Ns
  let allowed := snd G Ns
  let hasPins := CoverFrontier.contained_poly.comp ((allNeed_poly.comp region).prod allowed)
  let covers := Pendant.hits_poly.comp ((inner_poly.comp region).prod allowed)
  exact (bool_and' hasPins covers).comp packed

theorem endpoints_poly : ComputableInPolyTime
    (fun z : (WeightedQuery × Names) × RookNestedCut.Plan => endpoints z.1.1 z.1.2 z.2)
    (encPair R P) E := by
  let q := fst R P
  let plan := snd R P
  let weights := q.fst'.fst'.snd'
  let pins := allNeed_poly.comp (q.fst'.fst'.fst'.prod q.snd')
  let low := PendantCredit.conditioned_price_poly.comp (plan.prod (weights.prod (const ([] : Names))))
  let high := PendantCredit.conditioned_price_poly.comp (plan.prod (weights.prod pins))
  exact low.prod high

attribute [local irreducible] endpoints PendantCredit.conditionedPrice

theorem quote_cached_poly : ComputableInPolyTime
    (fun z : ((WeightedQuery × Names) × RookNestedCut.Plan × Ends) × Names =>
      quoteCached z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2) Ask C := by
  let package := fst S Ns
  let ctx := package.fst'
  let plan := package.snd'.fst'
  let prices := package.snd'.snd'
  let pins := snd S Ns
  let graph := ctx.fst'.fst'.fst'.prod ctx.snd'
  let amount := binary_sub' prices.snd' prices.fst'
  let cached := (CoverFrontier.conflicts_poly.comp (graph.prod (const ([] : Names)))).prod amount
  let quote := DemandUnions.quote_poly.comp (ctx.prod (plan.prod (prices.snd'.prod pins)))
  let empty := unary_le' ((length_list N).comp pins) (const 0)
  exact (empty.ite cached quote).of_enc_eq (fun ⟨ctx,pins⟩ => by cases pins <;> simp [quoteCached])

attribute [local irreducible] quoteCached

theorem price_cached_poly : ComputableInPolyTime
    (fun z : ((WeightedQuery × Names) × RookNestedCut.Plan × Ends) × States =>
      priceCached z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2) Batch Q := by
  let ctx := fst S Ms
  let allPins := allNeed_poly.comp (ctx.fst'.fst'.fst'.fst'.prod ctx.fst'.snd')
  let v := encPair Batch Ns
  have reduced := filterWithInput (test := fun (z : (((WeightedQuery × Names) × RookNestedCut.Plan × Ends) × States) ×
      Names) row => row != z.2) (fst Batch Ns).snd'
    (bool_not.comp (beq (snd v Ns) (fst v Ns).snd'))
  let selection := reduced.comp ((id' (encIn := Batch)).prod allPins)
  have rows := mapWithInput
    (f := fun (z : ((WeightedQuery × Names) × RookNestedCut.Plan × Ends) × States) pins =>
      quoteCached z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 pins)
    selection (quote_cached_poly.comp ((fst Batch Ns).fst'.prod (snd Batch Ns)))
  exact ctx.snd'.snd'.snd'.prod (CoverFrontier.frontier_poly.comp rows)

attribute [local irreducible] priceCached DemandUnions.collect CoverFrontier.emit

theorem use_endpoints_poly : ComputableInPolyTime
    (fun z : (WeightedQuery × Names) × RookNestedCut.Plan × Ends => useEndpoints z.1.1 z.1.2 z.2.1 z.2.2) S OQ := by
  let ctx := fst R (encPair P E)
  let prices := (snd R (encPair P E)).snd'
  let graph := ctx.fst'.fst'.fst'.prod ctx.snd'
  let family := DemandUnions.neighborhood_poly.comp graph
  let masks := DemandUnions.collect_poly.comp (ctx.snd'.prod family)
  let prepare := optionMapWithInput (f := fun (z : (WeightedQuery × Names) × RookNestedCut.Plan × Ends) rs =>
    priceCached z.1.1 z.1.2 z.2.1 z.2.2 rs) masks price_cached_poly
  let same := beq prices.fst' prices.snd'
  let single := (optionSome Q).comp (prices.snd'.prod (const ([] : List Choice)))
  exact same.ite single prepare

attribute [local irreducible] useEndpoints RookNestedCut.compile zeroTest

theorem prepare_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => prepare z.1 z.2) R OQ := by
  let g := (fst W Ns).fst'.fst'.prod (snd W Ns)
  let plan := RookNestedCut.compile_poly.comp (inner_poly.comp g)
  let packed := (fst R P).prod ((snd R P).prod endpoints_poly)
  have use := optionElimWithInput (body := fun (z : WeightedQuery × Names) p =>
    useEndpoints z.1 z.2 p (endpoints z.1 z.2 p)) plan (const none) (use_endpoints_poly.comp packed)
  exact (zero_test_poly.ite (const (encOut := OQ) (some ((0,[]) : PricedChoices))) use).of_enc_eq (fun z => by
    cases h : RookNestedCut.compile (CoverPlateau.inner z.1.1.1 z.2) <;> simp [prepare,h])

attribute [local irreducible] prepare

theorem offer_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => offer z.1 z.2) R OW := by
  let active := CoverFrontier.contained_poly.comp ((snd W Ns).prod (vertices_poly.comp (fst W Ns).fst'.fst'))
  have emit := optionElimWithInput (body := fun (z : WeightedQuery × Names) t => CoverFrontier.emit z.1 z.2 t)
    prepare_poly (const none) CoverFrontier.emit_poly
  let format := (fst W Ns).prod ((AutarkyProfile.dedup_poly N).comp (snd W Ns))
  exact ((active.ite emit (const none)).comp format).of_enc_eq (fun z => by
    cases h : prepare z.1 z.2.dedup <;> simp [offer,h])

attribute [local irreducible] offer

theorem at_boundary_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => atBoundary z.1 z.2) R OW := by
  let ctx := fst R Ns
  let search := DemandUnions.candidates_poly.comp ((fst W Ns).fst'.fst'.prod (snd W Ns))
  exact CoverEliminate.Order.Blocks.findSome_poly (offer := fun (z : WeightedQuery × Names) d => offer z.1 d)
    search (offer_poly.comp (ctx.fst'.prod (snd R Ns)))

theorem discover_poly (width : Nat) : ComputableInPolyTime (discover width) W OW :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := atBoundary)
    ((CoverPlateau.regions_poly width).comp (vertices_poly.comp (fst (encPair Es Es) N).fst'))
    at_boundary_poly

def portfolio (width k cap depth : Nat) (q : WeightedQuery) : Option Bool :=
  (discover width q).elim (DemandUnions.portfolio width k cap depth q)
    (fun reduced => (DemandUnions.portfolio width k cap depth reduced).orElse
      (fun _ => DemandUnions.portfolio width k cap depth q))

theorem portfolio_exact {width k cap depth : Nat} {q : WeightedQuery} {b : Bool}
    (answer : portfolio width k cap depth q = some b) : b = true ↔ weightedWithin q := by
  cases chosen : discover width q with
  | none => exact DemandUnions.portfolio_exact (by simpa [portfolio,chosen] using answer)
  | some rest =>
    cases new : DemandUnions.portfolio width k cap depth rest with
    | none => exact DemandUnions.portfolio_exact (by simpa [portfolio,chosen,new] using answer)
    | some value =>
      have same : value = b := by simpa [portfolio,chosen,new] using answer
      exact same ▸ ((DemandUnions.portfolio_exact new).trans (discover_exact chosen).symm)

theorem portfolio_preserves {width k cap depth : Nat} {q : WeightedQuery} {b : Bool}
    (old : DemandUnions.portfolio width k cap depth q = some b) :
    portfolio width k cap depth q = some b := by
  cases chosen : discover width q with
  | none => simpa [portfolio,chosen] using old
  | some rest =>
    cases new : DemandUnions.portfolio width k cap depth rest with
    | none => simpa [portfolio,chosen,new] using old
    | some value =>
      have valid := (DemandUnions.portfolio_exact new).trans (discover_exact chosen).symm
      have same := Bool.eq_iff_iff.mpr (valid.trans (DemandUnions.portfolio_exact old).symm)
      simp [portfolio,chosen,new,same]

attribute [local irreducible] discover DemandUnions.portfolio

theorem portfolio_poly (width k cap depth : Nat) :
    ComputableInPolyTime (portfolio width k cap depth) W OB := by
  let old := DemandUnions.portfolio_poly width k cap depth
  let i := encPair W W
  have use := optionElimWithInput (body := fun (_ : WeightedQuery × WeightedQuery) b => some b)
    (old.comp (snd W W)) (old.comp (fst W W)) ((optionSome B).comp (snd i B))
  exact (optionElimWithInput (body := fun (q : WeightedQuery) r =>
    (DemandUnions.portfolio width k cap depth r).orElse
      (fun _ => DemandUnions.portfolio width k cap depth q))
    (discover_poly width) old (use.of_enc_eq (fun p => by
      cases h : DemandUnions.portfolio width k cap depth p.2 <;> simp [h]))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ConstantProfile
