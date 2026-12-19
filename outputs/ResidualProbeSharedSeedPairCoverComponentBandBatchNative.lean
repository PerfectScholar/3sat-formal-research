import ResidualProbeSharedSeedPairCoverComponentBandBatch

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Parts := encList Ns
private abbrev X := encPair Es Es
private abbrev W := encWeightedQuery
private abbrev OW := encOption W
private abbrev OB := encOption B
private abbrev BN := encPair N N
private abbrev BL := encList BN
private abbrev R := encPair Es BN
private abbrev Rs := encList R
private abbrev P := encPair X N
private abbrev I := encPair P Ns

set_option maxHeartbeats 1500000

private theorem price_or_bounds_poly : ComputableInPolyTime (fun p : Input × Band =>
    match RookComponentPrice.minimum p.1 with
    | some price => (p.2.1+price,p.2.1+price)
    | none => p.2) (encPair X BN) BN := by
  let K := encPair X BN
  let cost := RookComponentPrice.minimum_poly.comp (fst X BN)
  let charge := binary_add' (fst K N).snd'.fst' (snd K N)
  let both := ((id' (encIn := N)).prod id').comp charge
  exact (optionElimWithInput (body := fun (p : Input × Band) n => (p.2.1+n,p.2.1+n))
    cost (snd X BN) both).of_enc_eq (fun p => by
      cases found : RookComponentPrice.minimum p.1 <;> simp [found])

theorem part_band_poly : ComputableInPolyTime (fun p : (Input × Nat) × List Nat =>
    partBand p.1.1 p.1.2 p.2) I BN := by
  let ctx := fst P Ns
  let p := ctx.fst'
  let names := snd P Ns
  let mass := CoverPlateau.listScore_poly.comp (p.snd'.prod names)
  let outside := binary_sub' ctx.snd' mass
  let subgraph := CoverPlateau.inner_poly.comp (p.fst'.prod names)
  exact (price_or_bounds_poly.comp ((subgraph.prod p.snd').prod (outside.prod ctx.snd'))).of_enc_eq
    (fun _ => rfl)

theorem merge_poly : ComputableInPolyTime (fun p : List Band × Nat => merge p.1 p.2)
    (encPair BL N) BN := by
  let rows := fst BL N
  let full := snd BL N
  let lower := (map (fst N N)).comp rows
  let upper := (map (snd N N)).comp rows
  exact (CoverPlateau.minFold_poly.comp (lower.prod full)).prod
    (CoverPlateau.minFold_poly.comp (upper.prod full))

private theorem whole_price_poly : ComputableInPolyTime (fun p : Input => ComplementJoin.totalCost (p,0)) X N :=
  ComplementJoin.total_cost_poly.comp (id'.prod (const (encOut := N) 0))

attribute [local irreducible] partBand merge ComplementJoin.totalCost

theorem separator_bands_poly (cap : Nat) : ComputableInPolyTime (separatorBands cap) X BN := by
  let leaves := (ComplementSeparator.Repeated.run_poly cap).snd'.comp
    (ComplementSeparator.input_poly.comp (fst Es Es))
  let stored := (id'.prod whole_price_poly).prod leaves
  let ctx := fst (encPair P Parts) Ns
  let part := snd (encPair P Parts) Ns
  let one := part_band_poly.comp (ctx.fst'.prod part)
  let rows := mapWithInput (f := fun (p : (Input × Nat) × List (List Nat)) names => partBand p.1.1 p.1.2 names)
    (snd P Parts) one
  exact ((merge_poly.comp (rows.prod (fst P Parts).snd')).comp stored).of_enc_eq (fun _ => rfl)

attribute [local irreducible] separatorBands

theorem estimate_poly (cap : Nat) : ComputableInPolyTime (estimate cap) X BN :=
  (optionElimWithInput (body := fun (_ : Input) price => (price,price))
    RookComponentPrice.local_minimum_poly (separator_bands_poly cap)
    ((snd X N).prod (snd X N))).of_enc_eq (fun p => by
      cases found : RookComponentPrice.localMinimum p <;> simp [estimate,found])

attribute [local irreducible] estimate

theorem catalog_poly (cap : Nat) : ComputableInPolyTime (catalog cap) X Rs := by
  let base := fst X Es
  let g := snd X Es
  let band := (estimate_poly cap).comp (g.prod base.snd')
  exact (mapWithInput (f := fun (p : Input) g => (g,estimate cap (g,p.2)))
    (Components.split_poly.comp (fst Es Es)) (g.prod band)).of_enc_eq (fun _ => rfl)

theorem closed_poly : ComputableInPolyTime closed R B :=
  decide_eq' (snd Es BN).fst' (snd Es BN).snd'

attribute [local irreducible] closed

theorem pending_poly : ComputableInPolyTime pending Rs Es :=
  (ComputableInPolyTime.flatten E).comp ((map (fst Es BN)).comp (filter (bool_not.comp closed_poly)))

theorem paid_poly : ComputableInPolyTime paid Rs N := by
  let contribution := closed_poly.ite (snd Es BN).fst' (const 0)
  exact (binary_sum.comp (map contribution)).of_enc_eq (fun _ => rfl)

theorem totals_poly : ComputableInPolyTime totals Rs BN :=
  (binary_sum.comp (map (snd Es BN).fst')).prod (binary_sum.comp (map (snd Es BN).snd'))

attribute [local irreducible] pending paid totals

theorem apply_rows_poly : ComputableInPolyTime (fun p : WeightedQuery × List Row => applyRows p.1 p.2)
    (encPair W Rs) OW := by
  let I := encPair W Rs
  let packed := (id' (encIn := I)).prod (totals_poly.comp (snd W Rs))
  let p := fst I BN
  let bounds := snd I BN
  let q := p.fst'
  let rows := p.snd'
  let enough := binary_le' bounds.snd' q.snd'
  let below := binary_lt' q.snd' bounds.fst'
  let moved := (pending_poly.comp rows).prod q.fst'.snd'
  let shifted := binary_sub' q.snd' (paid_poly.comp rows)
  let residual := (optionSome W).comp (moved.prod shifted)
  let found := anyWithInput (test := fun (_ : (WeightedQuery × List Row) × Band) r => closed r)
    rows (closed_poly.comp (snd (encPair I BN) R))
  let stage := enough.ite (const (some IndependentJoin.accepted))
    (below.ite (const (some WeightedTwins.rejected)) (found.ite residual (const none)))
  exact (stage.comp packed).of_enc_eq (fun p => by
    by_cases high : (totals p.2).2 ≤ p.1.2 <;> by_cases low : p.1.2 < (totals p.2).1 <;>
      cases filled : p.2.any closed <;> simp [applyRows,high,low,filled])

attribute [local irreducible] applyRows catalog

theorem plan_poly (cap : Nat) : ComputableInPolyTime (plan cap) W OW :=
  (apply_rows_poly.comp ((id' (encIn := W)).prod ((catalog_poly cap).comp (fst X N)))).of_enc_eq (fun _ => rfl)

def continueWith (cap : Nat) (q : WeightedQuery) : Option Bool :=
  (Closure.finish q).orElse (fun _ => ComplementSeparator.Repeated.solve cap q)

theorem continue_exact {cap : Nat} {q : WeightedQuery} {b : Bool}
    (answer : continueWith cap q = some b) : b = true ↔ weightedWithin q := by
  cases found : Closure.finish q with
  | none => exact ComplementSeparator.Repeated.solve_exact (by simpa [continueWith,found] using answer)
  | some result =>
    have same : result = b := by simpa [continueWith,found] using answer
    exact same ▸ Closure.finish_exact found

theorem continue_poly (cap : Nat) : ComputableInPolyTime (continueWith cap) W OB := by
  have combined := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) Closure.finish_poly
    (ComplementSeparator.Repeated.solve_poly cap) ((optionSome B).comp (snd W B))
  exact combined.of_enc_eq (fun q => by cases found : Closure.finish q <;> simp [continueWith,found])

def solve (cap : Nat) (q : WeightedQuery) : Option Bool := (plan cap q).bind (continueWith cap)

theorem solve_exact {cap : Nat} {q : WeightedQuery} {b : Bool} (answer : solve cap q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : plan cap q with
  | none => simp [solve,found] at answer
  | some residual =>
    have hit : continueWith cap residual = some b := by simpa [solve,found] using answer
    exact (continue_exact hit).trans (plan_exact found)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) W OB :=
  (optionElimWithInput (body := fun (_ : WeightedQuery) residual => continueWith cap residual) (plan_poly cap)
    (const none) ((continue_poly cap).comp (snd W W))).of_enc_eq
    (fun q => by cases found : plan cap q <;> simp [solve,found])

def portfolio (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve cap q).orElse (fun _ => ComplementSeparator.Repeated.portfolio cap width q)

theorem portfolio_exact {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (answer : portfolio cap width q = some b) : b = true ↔ weightedWithin q := by
  cases found : solve cap q with
  | none => exact ComplementSeparator.Repeated.portfolio_exact (by simpa [portfolio,found] using answer)
  | some value =>
    have same : value = b := by simpa [portfolio,found] using answer
    exact same ▸ solve_exact found

theorem portfolio_preserves {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (prior : ComplementSeparator.Repeated.portfolio cap width q = some b) : portfolio cap width q = some b := by
  cases found : solve cap q with
  | none => simp [portfolio,found,prior]
  | some value =>
    have same : value = b := Bool.eq_iff_iff.mpr
      ((solve_exact found).trans (ComplementSeparator.Repeated.portfolio_exact prior).symm)
    simp [portfolio,found,same]

theorem portfolio_poly (cap width : Nat) : ComputableInPolyTime (portfolio cap width) W OB := by
  have together := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) (solve_poly cap)
    (ComplementSeparator.Repeated.portfolio_poly cap width) ((optionSome B).comp (snd W B))
  exact together.of_enc_eq (fun q => by cases found : solve cap q <;> simp [portfolio,found])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands
