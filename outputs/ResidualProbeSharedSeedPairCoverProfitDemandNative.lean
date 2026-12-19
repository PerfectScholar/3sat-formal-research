import ResidualProbeSharedSeedPairCoverProfitDemandEntry
import ResidualProbeSharedSeedPairCoverFreeProjectionNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ProfitDemand

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin)
open DemandUnions (Names States)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ms := encList Ns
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
private abbrev OC := encOption Cs
private abbrev OB := encOption B
private abbrev Params := (WeightedQuery × Names) × RookNestedCut.Plan × Nat
private abbrev X := encPair R (encPair P N)

set_option maxHeartbeats 2100000

theorem keys_poly : ComputableInPolyTime keys Cs Ms := map (fst Ns N)

theorem new_masks_poly : ComputableInPolyTime
    (fun z : (Names × Table) × Names => newMasks z.1.1 z.2 z.1.2)
    (encPair (encPair Ns Cs) Ns) Ms := by
  let p := fst (encPair Ns Cs) Ns
  let keys := keys_poly.comp p.snd'
  let joined := DemandUnions.grow_poly.comp ((p.fst'.prod keys).prod (snd (encPair Ns Cs) Ns))
  let i := encPair Ms Ms
  have keep := filterWithInput (test := fun (z : States × States) row => !z.1.contains row)
    (snd Ms Ms) (bool_not.comp (contains (fst i Ns).fst' (snd i Ns)))
  exact keep.comp (keys.prod joined)

theorem quote_poly : ComputableInPolyTime
    (fun z : Params × States => quote (value z.1.1.1 z.1.2.1) z.1.2.2 z.2)
    (encPair X Ms) Cs := by
  let i := encPair X Ms
  let p := fst i Ns
  let mask := snd i Ns
  let ctx := p.fst'
  let plan := ctx.snd'.fst'
  let w := ctx.fst'.fst'.fst'.snd'
  let price := PendantCredit.conditioned_price_poly.comp (plan.prod (w.prod mask))
  have cost := mapWithInput (f := fun (z : Params × States) row => (row,value z.1.1.1 z.1.2.1 row))
    (snd X Ms) (mask.prod price)
  let h := encPair N Cs
  have cheap := filterWithInput (test := fun (z : Nat × Table) row => decide (row.2 < z.1))
    (snd N Cs) (binary_lt' (snd h C).snd' (fst h C).fst')
  exact cheap.comp (((fst X Ms).snd'.snd').prod cost)

attribute [local irreducible] newMasks quote

theorem extend_poly : ComputableInPolyTime
    (fun z : (Params × Table) × Names => extend z.1.1.1.2 z.2 (value z.1.1.1.1 z.1.1.2.1) z.1.1.2.2 z.1.2)
    (encPair (encPair X Cs) Ns) Cs := by
  let l := fst (encPair X Cs) Ns
  let ctx := l.fst'
  let names := ctx.fst'.snd'
  let fresh := new_masks_poly.comp ((names.prod l.snd').prod (snd (encPair X Cs) Ns))
  exact listAppend' l.snd' (quote_poly.comp (ctx.prod fresh))

theorem capped_poly : ComputableInPolyTime (fun z : Names × Table => capped z.1 z.2)
    (encPair Ns Cs) OC := by
  let n := (length_list N).comp (fst Ns Cs)
  let k := (length_list C).comp (snd Ns Cs)
  exact ((unary_le' k n).ite ((optionSome Cs).comp (snd Ns Cs)) (const none)).of_enc_eq
    (fun z => by simp [capped])

attribute [local irreducible] extend capped

theorem step_poly : ComputableInPolyTime
    (fun z : (Params × Option Table) × Names => step z.1.1.1.2 z.2
      (value z.1.1.1.1 z.1.1.2.1) z.1.1.2.2 z.1.2)
    (encPair (encPair X OC) Ns) OC := by
  let i := encPair (encPair X OC) Ns
  let p := fst i Cs
  let ctx := p.fst'.fst'
  let next := extend_poly.comp ((ctx.prod (snd i Cs)).prod p.snd')
  have good := capped_poly.comp (ctx.fst'.snd'.prod next)
  exact (optionElimWithInput
    (body := fun (z : (Params × Option Table) × Names) rows => capped z.1.1.1.2
      (extend z.1.1.1.2 z.2 (value z.1.1.1.1 z.1.1.2.1) z.1.1.2.2 rows))
    (fst (encPair X OC) Ns).snd' (const none) good).of_enc_eq (fun ⟨⟨_,state⟩,_⟩ => by cases state <;> rfl)

private def Fits (xs : Names) (h : Nat) (state : Option Table) : Prop :=
  ∀ rows, state = some rows → rows.length ≤ xs.length ∧ ∀ r ∈ rows, r.1.Sublist xs ∧ r.2 < h

private theorem fits_cap {xs : Names} {h : Nat} {rows : Table}
    (valid : ∀ r ∈ rows, r.1.Sublist xs ∧ r.2 < h) : Fits xs h (capped xs rows) := by
  intro next eq
  unfold capped at eq
  split at eq
  next room =>
    obtain rfl := Option.some.inj eq
    exact ⟨room,valid⟩
  next => contradiction

private theorem fits_step {xs pins : Names} {high : Nat} {state : Option Table} {price : Names → Nat}
    (h : Fits xs high state) : Fits xs high (step xs pins price high state) := by
  cases state with
  | none => simp [step,Fits]
  | some old =>
    apply fits_cap
    intro r hr
    unfold extend at hr
    rcases List.mem_append.mp hr with before | after
    · exact (h old rfl).2 r before
    · obtain ⟨source,_,cheap⟩ := mem_quote.mp after
      obtain ⟨inGrowth,absent⟩ := mem_new.mp source
      rcases List.mem_append.mp (List.mem_dedup.mp inGrowth) with existing | allocated
      · exact (absent existing).elim
      · obtain ⟨row,_,same⟩ := List.mem_map.mp allocated
        exact ⟨same ▸ DemandUnions.merge_sublist xs pins row,cheap⟩

theorem collect_poly : ComputableInPolyTime
    (fun z : Params × States => collect z.1.1.2 z.2 (value z.1.1.1 z.1.2.1) z.1.2.2)
    (encPair X Ms) OC := by
  let i := encPair X Ms
  let head := fst X Ms
  let names := head.fst'.snd'
  let sample := quote_poly.comp (head.prod (const ([[]] : States)))
  let init := capped_poly.comp (names.prod sample)
  let size (z : Params × States) := (i z).length
  have limit : PolyBounded size (fun z => size z*(6*size z+3)+1) :=
    (PolyBounded.self.mul (((PolyBounded.const 6).mul .self).add (.const 3))).add (.const 1)
  have rev : ComputableInPolyTime List.reverse Ms Ms := by fun_prop
  have scan := (foldlWith_spec (step := fun z state p => step z.1.2 p (value z.1.1 z.2.1) z.2.2 state)
    head (rev.comp (snd X Ms)) init step_poly
    (fun z _ state => Fits z.1.1.2 z.1.2.2 state)
    (fun z => fits_cap (fun row hr => by
      obtain ⟨on,_,cost⟩ := mem_quote.mp hr
      exact ⟨(List.mem_singleton.mp on).symm ▸ List.nil_sublist _,cost⟩))
    (fun _ _ _ _ _ hs => fits_step hs) limit (fun z _ state _ ok => by
      cases state with
      | none => simp [encOption_none]
      | some rows =>
        have ctx : (X z.1).length ≤ size z := length_le_encPair_left X Ms z
        have sizeR : (R z.1.1).length ≤ size z := (length_le_encPair_left R (encPair P N) z.1).trans ctx
        have labels : (Ns z.1.1.2).length ≤ size z := (length_le_encPair_right W Ns z.1.1).trans sizeR
        have sizePN : ((encPair P N) z.1.2).length ≤ size z :=
          (length_le_encPair_right R (encPair P N) z.1).trans ctx
        have budget : (N z.1.2.2).length ≤ size z := (length_le_encPair_right P N z.1.2).trans sizePN
        obtain ⟨length,entries⟩ := ok rows rfl
        have elements := length.trans ((SizedListEncoding.length_le (encA := N) _).trans labels)
        have packed := length_encList_le C rows (b := 3 * size z + 1) (fun r hr => by
          obtain ⟨live,value⟩ := entries r hr
          have left : (Ns r.1).length ≤ size z := (length_encList_sublist N live).trans labels
          have right : (N r.2).length ≤ size z := (length_encNat_mono (Nat.le_of_lt value)).trans budget
          rw [length_encPair]
          omega)
        rw [show 2 * (3 * size z + 1) + 1 = 6 * size z + 3 by omega] at packed
        have result : (Cs rows).length ≤ size z*(6*size z+3) :=
          packed.trans (Nat.mul_le_mul_right _ elements)
        simp only [encOption_some,List.length_cons]
        omega)).1
  exact scan.of_enc_eq (fun _ => by simp only [collect,List.foldr_eq_foldl_reverse,Function.comp_apply])

theorem savings_poly : ComputableInPolyTime
    (fun z : ((WeightedQuery × Names) × Nat) × Table => savings z.1.1.1 z.1.1.2 z.1.2 z.2)
    (encPair (encPair R N) Cs) Q := by
  let h := encPair (encPair R N) Cs
  let p := fst h C
  let ctx := p.fst'.fst'
  let row := snd h C
  let mask := CoverFrontier.conflicts_poly.comp ((ctx.fst'.fst'.fst'.prod ctx.snd').prod row.fst')
  let gain := binary_sub' p.fst'.snd' row.snd'
  have price := mapWithInput (f := fun (z : ((WeightedQuery × Names) × Nat) × Table) (row : Row) =>
    (CoverFrontier.conflicts z.1.1.1.1.1 z.1.1.2 row.1,z.1.2-row.2))
    (snd (encPair R N) Cs) (mask.prod gain)
  exact ((fst (encPair R N) Cs).snd').prod (CoverFrontier.frontier_poly.comp price)

attribute [local irreducible] collect savings

theorem with_plan_poly : ComputableInPolyTime
    (fun z : Params => withPlan z.1.1 z.1.2 z.2.1 z.2.2) X OQ := by
  let ctx := fst R (encPair P N)
  let needed := DemandUnions.neighborhood_poly.comp (ctx.fst'.fst'.fst'.prod ctx.snd')
  let ready := collect_poly.comp ((id' (encIn := X)).prod needed)
  let p := fst X Cs
  let rate := savings_poly.comp ((p.fst'.prod p.snd'.snd').prod (snd X Cs))
  exact optionMapWithInput (f := fun (z : Params) r => savings z.1.1 z.1.2 z.2.2 r) ready rate

attribute [local irreducible] withPlan RookNestedCut.compile

theorem prepare_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => prepare z.1 z.2) R OQ := by
  let ctx := (fst W Ns).fst'.fst'.prod (snd W Ns)
  let compile := RookNestedCut.compile_poly.comp (CoverPlateau.inner_poly.comp ctx)
  let source := fst R P
  let plan := snd R P
  let pins := CoverPlateau.allNeed_poly.comp (source.fst'.fst'.fst'.prod source.snd')
  let price := PendantCredit.conditioned_price_poly.comp (plan.prod (source.fst'.fst'.snd'.prod pins))
  let run := with_plan_poly.comp (source.prod (plan.prod price))
  exact (optionElimWithInput (body := fun (z : WeightedQuery × Names) plan => withPlan z.1 z.2 plan
    (value z.1 plan (CoverPlateau.allNeed z.1.1.1 z.2))) compile (const none) run).of_enc_eq (fun z => by
      cases h : RookNestedCut.compile (CoverPlateau.inner z.1.1.1 z.2) <;> simp [prepare,h])

attribute [local irreducible] prepare CoverFrontier.emit

theorem offer_core_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => offerCore z.1 z.2) R OW := by
  let active := CoverFrontier.contained_poly.comp ((snd W Ns).prod (vertices_poly.comp (fst W Ns).fst'.fst'))
  have emit := optionElimWithInput (body := fun (z : WeightedQuery × Names) t => CoverFrontier.emit z.1 z.2 t)
    prepare_poly (const none) CoverFrontier.emit_poly
  let format := (fst W Ns).prod ((AutarkyProfile.dedup_poly N).comp (snd W Ns))
  exact ((active.ite emit (const none)).comp format).of_enc_eq (fun z => by
    cases h : prepare z.1 z.2.dedup <;> simp [offerCore,h])

theorem offer_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => offer z.1 z.2) R OW :=
  offer_core_poly.comp FreeProjection.project_poly

attribute [local irreducible] offerCore

theorem at_boundary_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => atBoundary z.1 z.2) R OW := by
  let ctx := fst R Ns
  let search := DemandUnions.candidates_poly.comp ((fst W Ns).fst'.fst'.prod (snd W Ns))
  exact CoverEliminate.Order.Blocks.findSome_poly (offer := fun (z : WeightedQuery × Names) d => offerCore z.1 d)
    search (offer_core_poly.comp (ctx.fst'.prod (snd R Ns)))

theorem discover_core_poly (width : Nat) : ComputableInPolyTime (discoverCore width) W OW :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := atBoundary)
    ((CoverPlateau.regions_poly width).comp (vertices_poly.comp (fst (encPair Es Es) N).fst'))
    at_boundary_poly

theorem discover_poly (width : Nat) : ComputableInPolyTime (discover width) W OW :=
  (discover_core_poly width).comp FreeProjection.normalize_poly

def portfolio (width k cap depth : Nat) (q : WeightedQuery) : Option Bool :=
  (discover width q).elim (FreeProjection.portfolio width k cap depth q)
    (fun reduced => (FreeProjection.portfolio width k cap depth reduced).orElse
      (fun _ => FreeProjection.portfolio width k cap depth q))

theorem portfolio_exact {width k cap depth : Nat} {q : WeightedQuery} {b : Bool}
    (answer : portfolio width k cap depth q = some b) : b = true ↔ weightedWithin q := by
  cases chosen : discover width q with
  | none => exact FreeProjection.portfolio_exact (by simpa [portfolio,chosen] using answer)
  | some rest =>
    cases new : FreeProjection.portfolio width k cap depth rest with
    | none => exact FreeProjection.portfolio_exact (by simpa [portfolio,chosen,new] using answer)
    | some outcome =>
      have same : outcome = b := by simpa [portfolio,chosen,new] using answer
      exact same ▸ ((FreeProjection.portfolio_exact new).trans (discover_exact chosen).symm)

theorem portfolio_preserves {width k cap depth : Nat} {q : WeightedQuery} {b : Bool}
    (old : FreeProjection.portfolio width k cap depth q = some b) : portfolio width k cap depth q = some b := by
  cases chosen : discover width q with
  | none => simpa [portfolio,chosen] using old
  | some rest =>
    cases new : FreeProjection.portfolio width k cap depth rest with
    | none => simpa [portfolio,chosen,new] using old
    | some outcome =>
      have valid := (FreeProjection.portfolio_exact new).trans (discover_exact chosen).symm
      have same := Bool.eq_iff_iff.mpr (valid.trans (FreeProjection.portfolio_exact old).symm)
      simp [portfolio,chosen,new,same]

attribute [local irreducible] discover FreeProjection.portfolio

theorem portfolio_poly (width k cap depth : Nat) : ComputableInPolyTime (portfolio width k cap depth) W OB := by
  let old := FreeProjection.portfolio_poly width k cap depth
  let i := encPair W W
  have use := optionElimWithInput (body := fun (_ : WeightedQuery × WeightedQuery) b => some b)
    (old.comp (snd W W)) (old.comp (fst W W)) ((optionSome B).comp (snd i B))
  exact (optionElimWithInput (body := fun (q : WeightedQuery) r =>
    (FreeProjection.portfolio width k cap depth r).orElse
      (fun _ => FreeProjection.portfolio width k cap depth q))
    (discover_poly width) old (use.of_enc_eq (fun p => by
      cases h : FreeProjection.portfolio width k cap depth p.2 <;> simp [h]))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ProfitDemand
