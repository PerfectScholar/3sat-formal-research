import ResidualProbeSharedSeedPairCoverAdditiveFactors

/-! Charge component discovery, caching bounded factors, and binary replay. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery)
open CoverPlateau (ports listScore)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Edge := encPair N N
private abbrev Es := encList Edge
private abbrev Ns := encList N
private abbrev Groups := encList Ns
private abbrev W := encPair (encPair Es Es) N
private abbrev R := encPair W Ns
private abbrev G := encPair Es Ns
private abbrev C := encPair Ns N
private abbrev Rows := encList C
private abbrev Price := encPair Rows N
private abbrev F := encPair Ns Price
private abbrev Fs := encList F
private abbrev Exterior := encPair G Ns
private abbrev Q := encPair R Ns

set_option maxHeartbeats 1100000

private theorem isolated_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => isolated p.1 p.2) G Ns := by
  let ctx := encPair Ns Ns
  let p := fst ctx N
  let x := snd ctx N
  have filtered := filterWithInput (test := fun (p : List Nat × List Nat) x => !p.1.contains x)
    (snd Ns Ns) (bool_not.comp (contains p.fst' x))
  have ready := (vertices_poly.comp (fst Es Ns)).prod (snd Es Ns)
  exact filtered.comp ready

private theorem partition_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => partition p.1 p.2) G Groups := by
  have components := ((map vertices_poly).comp Components.split_poly).comp (fst Es Ns)
  have singleton : ComputableInPolyTime (fun x : Nat => [x]) N Ns := cons' id' (const [])
  exact (listAppend Ns).comp (components.prod ((map singleton).comp isolated_poly))

attribute [local irreducible] partition CoverPlateau.inner

theorem parts_poly : ComputableInPolyTime (fun p : Edges × List Nat => parts p.1 p.2) G Groups := by
  have input : ComputableInPolyTime (fun p : Edges × List Nat => (CoverPlateau.inner p.1 p.2,p.2)) G G :=
    CoverPlateau.inner_poly.prod (snd Es Ns)
  exact (partition_poly.comp input).of_enc_eq (fun _ => rfl)

private theorem adjacent_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) =>
    adjacent p.1 p.2.1 p.2.2) (encPair Es Edge) B := by
  let rows := fst Es Edge
  let e := snd Es Edge
  exact bool_or' (contains rows e) (contains rows (e.snd'.prod e.fst'))

theorem forced_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × List Nat => forced p.1.1 p.1.2 p.2)
      Exterior Ns := by
  let claim := encPair Exterior N
  let ctx := fst claim N
  let z := snd claim N
  let x := ctx.snd'
  have linked := adjacent_poly.comp (ctx.fst'.fst'.fst'.prod (z.prod x))
  have vacant := bool_not.comp (contains ctx.fst'.snd' z)
  have has := anyWithInput (test := fun (p : ((Edges × List Nat) × List Nat) × Nat) z =>
    !p.1.2.contains z && adjacent p.1.1.1 z p.2)
    (CoverPlateau.ports_poly.comp (fst Exterior N).fst') (bool_and' vacant linked)
  exact filterWithInput (test := fun (p : (Edges × List Nat) × List Nat) x =>
    (ports p.1.1 p.1.2).any fun z => !p.2.contains z && adjacent p.1.1 z x)
    (fst G Ns).snd' has

theorem cache_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List Nat => cache cap p.1 p.2) R F := by
  let xs := snd W Ns
  have fallback := CoverPlateau.listScore_poly.comp ((fst W Ns).fst'.snd'.prod xs)
  exact xs.prod ((CoverPlateau.costRows_poly cap).prod fallback)

attribute [local irreducible] cache parts forced

private theorem compileParts_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List (List Nat) =>
      if p.2.all (fun c => decide (c.length ≤ cap)) then some (p.2.map (cache cap p.1)) else none)
      (encPair W Groups) (encOption Fs) := by
  let input := encPair W Groups
  let q := fst input Ns
  let row := snd input Ns
  let chunks := snd W Groups
  have fit := allWithInput (test := fun (_ : WeightedQuery × List (List Nat)) p => decide (p.length ≤ cap))
    chunks (unary_le' ((length_list N).comp row) (const cap))
  have caches := mapWithInput (f := fun (p : WeightedQuery × List (List Nat)) c => cache cap p.1 c)
    chunks ((cache_poly cap).comp (q.fst'.prod row))
  exact fit.ite ((optionSome Fs).comp caches) (const none)

theorem compile_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List Nat => compile cap p.1 p.2) R (encOption Fs) := by
  let q := fst W Ns
  let xs := (AutarkyProfile.dedup_poly N).comp (snd W Ns)
  have chunks := parts_poly.comp (q.fst'.fst'.prod xs)
  exact (compileParts_poly cap).comp (q.prod chunks)

theorem factorCost_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Factor => factorCost p.1.1 p.1.2 p.2)
      (encPair G F) N := by
  let p := fst G F
  let f := snd G F
  have needed := forced_poly.comp ((p.fst'.prod f.fst').prod p.snd')
  exact CoverPlateau.readCost_poly.comp (f.snd'.prod needed)

theorem replay_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Factors => replay p.1.1 p.1.2 p.2) (encPair G Fs) N := by
  let i := encPair G Fs
  let q := fst i F
  let f := snd i F
  have applyFactor := factorCost_poly.comp (q.fst'.prod f)
  have costs := mapWithInput (f := fun (p : (Edges × List Nat) × Factors) f => factorCost p.1.1 p.1.2 f)
    (snd G Fs) applyFactor
  exact binary_sum.comp costs

attribute [local irreducible] compile replay

theorem evaluate_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (WeightedQuery × List Nat) × List Nat =>
      evaluate cap p.1.1 p.1.2 p.2) Q (encOption N) := by
  let before := fst Q Fs
  let f := snd Q Fs
  let g := before.fst'.fst'.fst'.fst'
  let outside := before.snd'
  exact optionMapWithInput (f := fun (p : (WeightedQuery × List Nat) × List Nat) f =>
    replay p.1.1.1.1 p.2 f)
    ((compile_poly cap).comp (fst R Ns)) (replay_poly.comp ((g.prod outside).prod f))

theorem keptOutside_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => keptOutside p.1 p.2) (encPair Ns Ns) Ns := by
  let q := encPair Ns Ns
  let input := fst q N
  let x := snd q N
  exact filterWithInput (test := fun (p : List Nat × List Nat) x => !p.1.contains x)
    ((AutarkyProfile.dedup_poly N).comp (snd Ns Ns)) (bool_not.comp (contains input.fst' x))

private theorem compareCost_poly :
    ComputableInPolyTime (fun p : ((WeightedQuery × List Nat) × List Nat) × Nat =>
      Pendant.hits (Pivot.drop p.1.1.1.1.1 p.1.1.2) p.1.2 &&
      decide (listScore p.1.1.1.1.2 p.1.2 + p.2 ≤ p.1.1.1.2)) (encPair Q N) B := by
  let ctx := fst Q N
  let q := ctx.fst'.fst'
  let exterior := ctx.snd'
  let cost := snd Q N
  have remaining := Components.drop_poly.comp (q.fst'.fst'.prod ctx.fst'.snd')
  have cover := Pendant.hits_poly.comp (remaining.prod exterior)
  have used := CoverPlateau.listScore_poly.comp (q.fst'.snd'.prod exterior)
  exact bool_and' cover (binary_le' (binary_add' used cost) q.snd')

theorem decideAt_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (WeightedQuery × List Nat) × List Nat =>
      decideAt cap p.1.1 p.1.2 p.2) Q (encOption B) := by
  let q := fst R Ns
  let selected := snd R Ns
  have outside := keptOutside_poly.comp (q.snd'.prod selected)
  have decideCost := optionMapWithInput (f := fun (p : (WeightedQuery × List Nat) × List Nat) c =>
      Pendant.hits (Pivot.drop p.1.1.1.1 p.1.2) p.2 &&
        decide (listScore p.1.1.1.2 p.2 + c ≤ p.1.1.2))
    (evaluate_poly cap) compareCost_poly
  exact decideCost.comp (q.prod outside)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive
