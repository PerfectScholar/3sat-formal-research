import ResidualProbeSharedSeedPairCoverSeparatorPlan

/-! The cut scan uses only structure, and the selected plan reuses all factor tables. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverSeparator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Leaves.Closure.Joint.Neighborhood.Crown (incident)
open TwinQuotient (WeightedQuery)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev W := encPair (encPair Es Es) N
private abbrev G := encPair Es Ns
private abbrev Cut := encPair G Ns
private abbrev R := encPair W Ns
private abbrev Build := encPair R Ns
private abbrev C := encPair Ns N
private abbrev Prices := encPair (encList C) N
private abbrev Fs := encList (encPair Ns Prices)
private abbrev P := encPair (encPair Ns Es) Fs
private abbrev AdmittedInput := encPair (encPair P Ns) Ns
private abbrev States := encPair (encPair W P) Ns
private abbrev State := encPair States Ns
private abbrev Replay := encPair (encPair R P) Ns

set_option maxHeartbeats 1000000

theorem remaining_poly : ComputableInPolyTime (fun p : List Nat × List Nat => remaining p.1 p.2)
    (encPair Ns Ns) Ns := by
  let input := encPair Ns Ns
  let q := fst input N
  let x := snd input N
  exact filterWithInput (test := fun (p : List Nat × List Nat) x => !p.2.contains x)
    (fst Ns Ns) (bool_not.comp (contains q.snd' x))

private theorem incident_poly : ComputableInPolyTime (fun p : Edges × List Nat => incident p.1 p.2) G Es := by
  let q := fst G E
  let e := snd G E
  exact filterWithInput (test := fun (p : Edges × List Nat) e => p.2.contains e.1 || p.2.contains e.2)
    (fst Es Ns) (bool_or' (contains q.snd' e.fst') (contains q.snd' e.snd'))

theorem retained_poly : ComputableInPolyTime (fun p : (Edges × List Nat) × List Nat =>
    retained p.1.1 p.1.2 p.2) Cut Es := by
  let base := fst G Ns
  let cut := snd G Ns
  have edges := incident_poly.comp base
  have branch := remaining_poly.comp (base.snd'.prod cut)
  exact Components.drop_poly.comp (edges.prod branch)

attribute [local irreducible] remaining retained

theorem screen_poly (cap : Nat) : ComputableInPolyTime (fun p : (Edges × List Nat) × List Nat =>
    screen cap p.1.1 p.1.2 p.2) Cut B := by
  let ctx := fst G Ns
  let cut := (AutarkyProfile.dedup_poly N).comp (snd G Ns)
  have branch := remaining_poly.comp (ctx.snd'.prod cut)
  have names := (AutarkyProfile.dedup_poly N).comp branch
  have chunks := CoverAdditive.parts_poly.comp (ctx.fst'.prod names)
  exact allWithInput (test := fun (_ : (Edges × List Nat) × List Nat) p => decide (p.length ≤ cap))
    chunks (unary_le' ((length_list N).comp (snd Cut Ns)) (const cap))

theorem firstCut_poly (width cap : Nat) :
    ComputableInPolyTime (fun p : Edges × List Nat => firstCut width cap p.1 p.2) G (encOption Ns) := by
  have cuts := (CoverPlateau.regions_poly width).comp ((AutarkyProfile.dedup_poly N).comp (snd Es Ns))
  exact findWithInput (test := fun (p : Edges × List Nat) cut => screen cap p.1 p.2 cut)
    cuts (screen_poly cap)

theorem cacheAt_poly (cap : Nat) : ComputableInPolyTime (fun p : (WeightedQuery × List Nat) × List Nat =>
    cacheAt cap p.1.1 p.1.2 p.2) Build (encOption P) := by
  let base := fst R Ns
  let cut := (AutarkyProfile.dedup_poly N).comp (snd R Ns)
  have branch := remaining_poly.comp (base.snd'.prod cut)
  have sub := (CoverAdditive.compile_poly cap).comp (base.fst'.prod branch)
  have remain := retained_poly.comp ((base.fst'.fst'.fst'.prod base.snd').prod cut)
  let i := fst Build Fs
  let f := snd Build Fs
  have pair := cut.prod remain
  exact optionMapWithInput (f := fun (p : (WeightedQuery × List Nat) × List Nat) fs =>
      ((p.2.dedup,retained p.1.1.1.1 p.1.2 p.2.dedup),fs)) sub ((pair.comp i).prod f)

theorem compile_poly (width cap : Nat) : ComputableInPolyTime (fun p : WeightedQuery × List Nat =>
    compile width cap p.1 p.2) R (encOption P) := by
  let q := fst W Ns
  let xs := snd W Ns
  have locate := (firstCut_poly width cap).comp (q.fst'.fst'.prod xs)
  exact optionElimWithInput (body := fun (p : WeightedQuery × List Nat) cut => cacheAt cap p.1 p.2 cut)
    locate (const none) (cacheAt_poly cap)

theorem admitted_poly : ComputableInPolyTime (fun p : (Plan × List Nat) × List Nat =>
    admitted p.1.1 p.1.2 p.2) AdmittedInput B := by
  let ctx := fst (encPair P Ns) Ns
  let selected := snd (encPair P Ns) Ns
  have fixed := (listAppend N).comp (ctx.snd'.prod selected)
  exact Pendant.hits_poly.comp (ctx.fst'.fst'.snd'.prod fixed)

theorem stateCost_poly : ComputableInPolyTime (fun p : ((WeightedQuery × Plan) × List Nat) × List Nat =>
    stateCost p.1.1.1 p.1.1.2 p.1.2 p.2) State N := by
  let ctx := fst States Ns
  let q := ctx.fst'.fst'
  let plan := ctx.fst'.snd'
  let chosen := snd States Ns
  have fixed := (listAppend N).comp (ctx.snd'.prod chosen)
  have cost := CoverPlateau.listScore_poly.comp (q.fst'.snd'.prod chosen)
  have factors := CoverAdditive.replay_poly.comp ((q.fst'.fst'.prod fixed).prod plan.snd')
  exact binary_add' cost factors

attribute [local irreducible] admitted stateCost

theorem statePrices_poly (width : Nat) : ComputableInPolyTime (fun p : (WeightedQuery × Plan) × List Nat =>
    statePrices width p.1.1 p.1.2 p.2) States Ns := by
  let ctx := fst States Ns
  let selected := snd States Ns
  let cut := (fst (encPair W P) Ns).snd'.fst'.fst'
  have options := (Pendant.alternatives_poly width).comp cut
  have passes := admitted_poly.comp ((ctx.fst'.snd'.prod ctx.snd').prod selected)
  have prices := filterWithInput (test := fun (p : (WeightedQuery × Plan) × List Nat) sel =>
    admitted p.1.2 p.2 sel) options passes
  exact mapWithInput (f := fun (p : (WeightedQuery × Plan) × List Nat) sel =>
    stateCost p.1.1 p.1.2 p.2 sel) prices stateCost_poly

attribute [local irreducible] statePrices

theorem replay_poly (width : Nat) : ComputableInPolyTime
    (fun p : ((WeightedQuery × List Nat) × Plan) × List Nat => replay width p.1.1.1 p.1.1.2 p.1.2 p.2)
      Replay N := by
  let ctx := fst (encPair R P) Ns
  let outside := snd (encPair R P) Ns
  let q := ctx.fst'.fst'
  let xs := (AutarkyProfile.dedup_poly N).comp ctx.fst'.snd'
  let plan := ctx.snd'
  have market := (statePrices_poly width).comp ((q.prod plan).prod outside)
  have paid := CoverPlateau.listScore_poly.comp (q.fst'.snd'.prod xs)
  exact CoverPlateau.minFold_poly.comp (market.prod paid)

attribute [local irreducible] replay compile

theorem minimumAt_poly (width cap : Nat) : ComputableInPolyTime (fun p : (WeightedQuery × List Nat) × List Nat =>
    minimumAt width cap p.1.1 p.1.2 p.2) Build (encOption N) := by
  let ctx := fst Build P
  let plan := snd Build P
  have outside := CoverAdditive.keptOutside_poly.comp (ctx.fst'.snd'.prod ctx.snd')
  have cached := (compile_poly width cap).comp (fst R Ns)
  have applyPlan := (replay_poly width).comp ((ctx.fst'.prod plan).prod outside)
  exact optionMapWithInput (f := fun (p : (WeightedQuery × List Nat) × List Nat) plan =>
    replay width p.1.1 p.1.2 plan (CoverAdditive.keptOutside p.1.2 p.2)) cached applyPlan

attribute [local irreducible] minimumAt

theorem solve_poly (width cap : Nat) : ComputableInPolyTime (solve width cap) W (encOption B) := by
  let graph := (fst (encPair Es Es) N).fst'
  have ready : ComputableInPolyTime (fun q : WeightedQuery => ((q,vertices q.1.1),([] : List Nat))) W Build :=
    ((id' (encIn := W)).prod (vertices_poly.comp graph)).prod (const (encOut := Ns) [])
  have prices := (minimumAt_poly width cap).comp ready
  exact optionMapWithInput (f := fun (q : WeightedQuery) c => decide (c ≤ q.2))
    prices (binary_le' (snd W N) (fst W N).snd')

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverSeparator
