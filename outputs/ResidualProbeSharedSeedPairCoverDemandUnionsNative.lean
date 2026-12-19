import ResidualProbeSharedSeedPairCoverDemandUnions
import ResidualProbeSharedSeedPairCoverFrontierNative
import ResidualProbeSharedSeedPairCoverTwoPortClosureNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DemandUnions

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin)
open CoverFrontier (Choice Choices PricedChoices)
open CoverPlateau (allNeed_poly need_poly ports_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ms := encList Ns
private abbrev Os := encOption Ms
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev R := encPair W Ns
private abbrev P := encList (encPair Es (encPair Ns (encList (encPair N E))))
private abbrev C := encPair Ns N
private abbrev Cs := encList C
private abbrev Q := encPair N Cs
private abbrev OQ := encOption Q
private abbrev OW := encOption W
private abbrev G := encPair Es Ns

set_option maxHeartbeats 2200000

theorem merge_poly : ComputableInPolyTime (fun z : Names × Names × Names => merge z.1 z.2.1 z.2.2)
    (encPair Ns (encPair Ns Ns)) Ns := by
  let i := encPair Ns (encPair Ns Ns)
  let ctx := (fst i N).snd'
  let name := snd i N
  exact filterWithInput (test := fun (z : Names × Names × Names) x => z.2.1.contains x || z.2.2.contains x)
    (fst Ns (encPair Ns Ns)) (bool_or' (contains ctx.fst' name) (contains ctx.snd' name))

theorem grow_poly : ComputableInPolyTime (fun z : (Names × States) × Names => grow z.1.1 z.1.2 z.2)
    (encPair (encPair Ns Ms) Ns) Ms := by
  let i := encPair (encPair Ns Ms) Ns
  let ctx := fst i Ns
  let original := (fst (encPair Ns Ms) Ns).snd'
  have joined := mapWithInput (f := fun (z : (Names × States) × Names) row => merge z.1.1 z.2 row)
    original (merge_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod (snd i Ns))))
  exact (AutarkyProfile.dedup_poly Ns).comp (listAppend' original joined)

attribute [local irreducible] grow

theorem advance_poly :
    ComputableInPolyTime (fun z : (Names × Option States) × Names => advance z.1.1 z.2 z.1.2)
      (encPair (encPair Ns Os) Ns) Os := by
  let i := encPair (encPair Ns Os) Ns
  let ctx := fst i Ms
  let xs := ctx.fst'.fst'
  let new := grow_poly.comp ((xs.prod (snd i Ms)).prod ctx.snd')
  have good := unary_le' ((length_list Ns).comp new) ((length_list N).comp xs)
  have checked := good.ite ((optionSome Ms).comp new) (const (encOut := Os) none)
  have onSome : ComputableInPolyTime
      (fun z : ((Names × Option States) × Names) × States =>
        if (grow z.1.1.1 z.2 z.1.2).length ≤ z.1.1.1.length
        then some (grow z.1.1.1 z.2 z.1.2) else none) (encPair i Ms) Os :=
    checked.of_enc_eq (fun _ => by simp)
  exact (optionElimWithInput (body := fun (z : (Names × Option States) × Names) states =>
    if (grow z.1.1 states z.2).length ≤ z.1.1.length then some (grow z.1.1 states z.2) else none)
      (fst (encPair Ns Os) Ns).snd' (const none)
      onSome).of_enc_eq (fun z => by cases z.1.2 <;> rfl)

private def Bounded (xs : Names) (states : Option States) : Prop :=
  ∀ rows, states = some rows → rows.length ≤ xs.length ∧ ∀ r ∈ rows, r.Sublist xs

private theorem seed_bounded (xs : Names) : Bounded xs (seed xs) := by
  intro rows h
  by_cases ok : 1 ≤ xs.length
  · have eq : ([[]] : States) = rows := by simpa [seed,ok] using h
    subst rows
    exact ⟨ok,fun s hs => (List.mem_singleton.mp hs).symm ▸ List.nil_sublist xs⟩
  · simp [seed,ok] at h

private theorem advance_bounded {xs pins : Names} {state : Option States} (h : Bounded xs state) :
    Bounded xs (advance xs pins state) := by
  intro rows result
  cases state with
  | none => simp [advance] at result
  | some old =>
    by_cases ok : (grow xs old pins).length ≤ xs.length
    · have eq : grow xs old pins = rows := by simpa [advance,ok] using result
      subst rows
      refine ⟨ok,?_⟩
      intro r hr
      unfold grow at hr
      rcases List.mem_append.mp (List.mem_dedup.mp hr) with prior | next
      · exact (h old rfl).2 r prior
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp next
        exact merge_sublist xs pins a
    · simp [advance,ok] at result

theorem collect_poly : ComputableInPolyTime (fun z : Names × States => collect z.1 z.2)
    (encPair Ns Ms) Os := by
  let bits (z : Names × States) := ((encPair Ns Ms) z).length
  have size : PolyBounded bits (fun z => bits z*(2*bits z+1)+1) :=
    (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1))).add (.const 1)
  have initial : ComputableInPolyTime (fun z : Names × States => seed z.1) (encPair Ns Ms) Os := by
    let n := (length_list N).comp (fst Ns Ms)
    exact ((unary_le' (const 1) n).ite (const (encOut := Os) (some [[]])) (const none)).of_enc_eq
      (fun z => by simp [seed])
  have reverseMs : ComputableInPolyTime List.reverse Ms Ms := by fun_prop
  have scan := (foldlWith_spec (step := fun xs state pins => advance xs pins state)
    (fst Ns Ms) (reverseMs.comp (snd Ns Ms)) initial advance_poly
    (fun z _ state => Bounded z.1 state)
    (fun z => seed_bounded z.1) (fun _ _ _ _ _ h => advance_bounded h) size
    (fun z _ state _ valid => by
      cases state with
      | none => simp [encOption_none]
      | some rows =>
        have base : (Ns z.1).length ≤ bits z := length_le_encPair_left Ns Ms z
        have n : z.1.length ≤ bits z := (SizedListEncoding.length_le (encA := N) z.1).trans base
        obtain ⟨count,scope⟩ := valid rows rfl
        have sz := length_encList_le Ns rows (b := bits z) (fun row h =>
          (length_encList_sublist N (scope row h)).trans base)
        have upper : (Ms rows).length ≤ bits z * (2*bits z+1) :=
          sz.trans (Nat.mul_le_mul_right (2*bits z+1) (count.trans n))
        simp only [encOption_some,List.length_cons]
        omega)).1
  exact scan.of_enc_eq (fun z => by simp only [collect,List.foldr_eq_foldl_reverse,Function.comp_apply])

theorem neighborhood_poly :
    ComputableInPolyTime (fun z : Edges × Names => neighborhood z.1 z.2) G Ms := by
  exact mapWithInput (f := fun (z : Edges × Names) p => CoverPlateau.need z.1 z.2 p)
    ports_poly need_poly

private abbrev QuoteInput := encPair R (encPair P (encPair N Ns))
private abbrev Prepared := encPair R (encPair P (encPair N Ms))
private abbrev PriceInput := encPair R (encPair Ms P)

theorem quote_poly : ComputableInPolyTime
    (fun z : (WeightedQuery × Names) × RookNestedCut.Plan × Nat × Names =>
      quote z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2) QuoteInput C := by
  let q := fst R (encPair P (encPair N Ns))
  let req := snd R (encPair P (encPair N Ns))
  let pins := req.snd'.snd'
  let p := PendantCredit.conditioned_price_poly.comp (req.fst'.prod (q.fst'.fst'.snd'.prod pins))
  let labels := CoverFrontier.conflicts_poly.comp ((q.fst'.fst'.fst'.prod q.snd').prod pins)
  exact labels.prod (binary_sub' req.snd'.fst' p)

theorem priced_poly : ComputableInPolyTime
    (fun z : (WeightedQuery × Names) × States × RookNestedCut.Plan => priced z.1.1 z.1.2 z.2.1 z.2.2)
    PriceInput Q := by
  let q := fst R (encPair Ms P)
  let extra := snd R (encPair Ms P)
  let pins := allNeed_poly.comp (q.fst'.fst'.fst'.prod q.snd')
  let ready := (id' (encIn := PriceInput)).prod pins
  let i := encPair PriceInput Ns
  let data := fst PriceInput Ns
  let req := snd PriceInput Ns
  let high := PendantCredit.conditioned_price_poly.comp (data.snd'.snd'.prod (data.fst'.fst'.fst'.snd'.prod req))
  have cheaper := filterWithInput
    (test := fun (z : ((WeightedQuery × Names) × States × RookNestedCut.Plan) × Names) p => p != z.2)
    (fst PriceInput Ns).snd'.fst' (bool_not.comp (beq (snd i Ns) (fst i Ns).snd'))
  let pack := data.fst'.prod (data.snd'.snd'.prod (high.prod cheaper))
  let ctx := fst Prepared Ns
  have quotes := mapWithInput
    (f := fun (z : (WeightedQuery × Names) × RookNestedCut.Plan × Nat × States) p =>
      quote z.1.1 z.1.2 z.2.1 z.2.2.1 p)
    (snd R (encPair P (encPair N Ms))).snd'.snd'
    (quote_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (ctx.snd'.snd'.fst'.prod (snd Prepared Ns)))))
  have finish := (snd R (encPair P (encPair N Ms))).snd'.fst'.prod (CoverFrontier.frontier_poly.comp quotes)
  exact (finish.comp (pack.comp ready)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] priced collect CoverFrontier.emit

theorem prepare_poly : ComputableInPolyTime (fun q : WeightedQuery × Names => prepare q.1 q.2) R OQ := by
  let ctx := (fst W Ns).fst'.fst'.prod (snd W Ns)
  let known := collect_poly.comp ((snd W Ns).prod (neighborhood_poly.comp ctx))
  let i := encPair R Ms
  let raw := (fst R Ms).fst'.fst'.fst'.prod (fst R Ms).snd'
  let plan := RookNestedCut.compile_poly.comp (CoverPlateau.inner_poly.comp raw)
  let data := fst i P
  have compose := priced_poly.comp (data.fst'.prod (data.snd'.prod (snd i P)))
  have read := optionMapWithInput
    (f := fun (z : (WeightedQuery × Names) × States) ps => priced z.1.1 z.1.2 z.2 ps) plan compose
  exact (optionElimWithInput (body := fun (q : WeightedQuery × Names) rs =>
    (RookNestedCut.compile (CoverPlateau.inner q.1.1.1 q.2)).map (priced q.1 q.2 rs))
    known (const none) read).of_enc_eq (fun q => by
      cases h : collect q.2 (neighborhood q.1.1.1 q.2) <;> simp [prepare,h])

attribute [local irreducible] prepare

theorem offer_poly : ComputableInPolyTime (fun q : WeightedQuery × Names => offer q.1 q.2) R OW := by
  let active := CoverFrontier.contained_poly.comp ((snd W Ns).prod (vertices_poly.comp (fst W Ns).fst'.fst'))
  have emit := optionElimWithInput (body := fun (q : WeightedQuery × Names) p => CoverFrontier.emit q.1 q.2 p)
    prepare_poly (const none) CoverFrontier.emit_poly
  let normalize := (fst W Ns).prod ((AutarkyProfile.dedup_poly N).comp (snd W Ns))
  exact ((active.ite emit (const none)).comp normalize).of_enc_eq (fun q => by
    cases h : prepare q.1 q.2.dedup <;> simp [offer,h])

attribute [local irreducible] CoverAdditive.parts offer

theorem candidates_poly :
    ComputableInPolyTime (fun z : Edges × Names => candidates z.1 z.2) G Ms := by
  let q := fst G N
  let x := snd G N
  have keep := filterWithInput (test := fun (z : Edges × Names) x => !z.2.contains x)
    (vertices_poly.comp (fst Es Ns)) (bool_not.comp (contains q.snd' x))
  exact (CoverAdditive.parts_poly.comp ((fst Es Ns).prod keep)).of_enc_eq (fun _ => rfl)

theorem at_boundary_poly :
    ComputableInPolyTime (fun z : WeightedQuery × Names => atBoundary z.1 z.2) R OW := by
  let t := fst R Ns
  let picks := candidates_poly.comp ((fst W Ns).fst'.fst'.prod (snd W Ns))
  exact CoverEliminate.Order.Blocks.findSome_poly (offer := fun (z : WeightedQuery × Names) r => offer z.1 r)
    picks (offer_poly.comp (t.fst'.prod (snd R Ns)))

theorem discover_poly (width : Nat) : ComputableInPolyTime (discover width) W OW :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := atBoundary)
    ((CoverPlateau.regions_poly width).comp (vertices_poly.comp (fst (encPair Es Es) N).fst'))
    at_boundary_poly

def portfolio (width k cap depth : Nat) (q : WeightedQuery) : Option Bool :=
  (discover width q).elim (TwoPortPrices.Closure.portfolio k cap depth q)
    (fun reduced => (TwoPortPrices.Closure.portfolio k cap depth reduced).orElse
      (fun _ => TwoPortPrices.Closure.portfolio k cap depth q))

theorem portfolio_exact {width k cap depth : Nat} {q : WeightedQuery} {b : Bool}
    (answer : portfolio width k cap depth q = some b) : b = true ↔ weightedWithin q := by
  cases chosen : discover width q with
  | none => exact TwoPortPrices.Closure.portfolio_exact (by simpa [portfolio,chosen] using answer)
  | some rest =>
    cases new : TwoPortPrices.Closure.portfolio k cap depth rest with
    | none => exact TwoPortPrices.Closure.portfolio_exact (by simpa [portfolio,chosen,new] using answer)
    | some result =>
      have same : result = b := by simpa [portfolio,chosen,new] using answer
      exact same ▸ ((TwoPortPrices.Closure.portfolio_exact new).trans (discover_exact chosen).symm)

theorem portfolio_preserves {width k cap depth : Nat} {q : WeightedQuery} {b : Bool}
    (prior : TwoPortPrices.Closure.portfolio k cap depth q = some b) : portfolio width k cap depth q = some b := by
  cases chosen : discover width q with
  | none => simpa [portfolio,chosen] using prior
  | some rest =>
    cases new : TwoPortPrices.Closure.portfolio k cap depth rest with
    | none => simpa [portfolio,chosen,new] using prior
    | some result =>
      have valid := (TwoPortPrices.Closure.portfolio_exact new).trans (discover_exact chosen).symm
      have eq := Bool.eq_iff_iff.mpr (valid.trans (TwoPortPrices.Closure.portfolio_exact prior).symm)
      simp [portfolio,chosen,new,eq]

attribute [local irreducible] discover TwoPortPrices.Closure.portfolio

theorem portfolio_poly (width k cap depth : Nat) :
    ComputableInPolyTime (portfolio width k cap depth) W (encOption B) := by
  let old := TwoPortPrices.Closure.portfolio_poly k cap depth
  let i := encPair W W
  have use := optionElimWithInput (body := fun (_ : WeightedQuery × WeightedQuery) b => some b)
    (old.comp (snd W W)) (old.comp (fst W W)) ((optionSome B).comp (snd i B))
  exact (optionElimWithInput (body := fun (q : WeightedQuery) r =>
    (TwoPortPrices.Closure.portfolio k cap depth r).orElse
      (fun _ => TwoPortPrices.Closure.portfolio k cap depth q))
    (discover_poly width) old (use.of_enc_eq (fun p => by
      cases h : TwoPortPrices.Closure.portfolio k cap depth p.2 <;> simp [h]))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DemandUnions
