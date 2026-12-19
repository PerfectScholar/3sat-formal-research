import ResidualProbeSharedSeedPairCoverFactoredRewriteEntry
import ResidualProbeSharedSeedPairCoverProfitDemandNative
import ResidualProbeSharedSeedPairCoverAdditiveNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery)
open DemandUnions (Names)
open CoverFrontier (NamedChoices)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev R := encPair W Ns
private abbrev C := encPair Ns N
private abbrev Cs := encList C
private abbrev Q := encPair N Cs
private abbrev RF := encPair Ns Q
private abbrev RFS := encList RF
private abbrev ORF := encOption RF
private abbrev ORFS := encOption RFS
private abbrev L := encPair N C
private abbrev Ls := encList L
private abbrev F := encPair Ns (encPair N Ls)
private abbrev Fs := encList F
private abbrev OFs := encOption Fs

set_option maxHeartbeats 1900000

private theorem pack_poly : ComputableInPolyTime pack (encList ORF) ORFS := by
  let enc := encList ORF
  have empty : ComputableInPolyTime Option.isNone ORF B :=
    (bool_not.comp (optionIsSome (id' (encIn := ORF)))).of_enc_eq (fun p => by cases p <;> rfl)
  let failed := anyWithInput (test := fun (_ : List (Option RawFactor)) x => x.isNone)
    (id' (encIn := enc)) (empty.comp (snd enc ORF))
  let payload := optionGetDWithInput (id' (encIn := ORF)) (const (([],0,[]) : RawFactor))
  exact failed.ite (const none) ((optionSome RFS).comp (map payload))

private theorem preparePart_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Names => preparePart p.1 p.2) R ORF :=
  optionMapWithInput (f := fun (p : WeightedQuery × Names) x => (p.2,x))
    ProfitDemand.prepare_poly ((fst R Q).snd'.prod (snd R Q))

attribute [local irreducible] pack preparePart CoverAdditive.parts

theorem raw_poly : ComputableInPolyTime (fun p : WeightedQuery × Names => raw p.1 p.2) R ORFS := by
  have part : ComputableInPolyTime (fun p : WeightedQuery × Names => CoverAdditive.parts p.1.1.1 p.2)
      R (encList Ns) := CoverAdditive.parts_poly.comp ((fst W Ns).fst'.fst'.prod (snd W Ns))
  have entry : ComputableInPolyTime (fun p : (WeightedQuery × Names) × Names => preparePart p.1.1 p.2)
      (encPair R Ns) ORF := preparePart_poly.comp ((fst R Ns).fst'.prod (snd R Ns))
  have all : ComputableInPolyTime
      (fun p : WeightedQuery × Names => (CoverAdditive.parts p.1.1.1 p.2).map (preparePart p.1))
        R (encList ORF) := mapWithInput (f := fun (p : WeightedQuery × Names) xs => preparePart p.1 xs) part entry
  exact (pack_poly.comp all).of_enc_eq (fun _ => rfl)

private theorem stride_poly : ComputableInPolyTime stride RFS N := by
  let lengths := map ((unary_to_binary.comp (length_list C)).comp (snd Ns Q).snd')
  exact binary_add' (binary_sum.comp lengths) (const 1)

private abbrev Head := encPair N N
private abbrev Point := encPair RF U

private theorem named_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × (RawFactor × Nat) => named p.1.1 p.1.2 p.2) (encPair Head Point) F := by
  let head := fst Head Point
  let p := snd Head Point
  let base := binary_add' head.fst' (binary_mul' head.snd' (unary_to_binary.comp p.snd'))
  let labels := CoverFrontier.label_poly.comp (p.fst'.snd'.snd'.prod base)
  exact p.fst'.fst'.prod (p.fst'.snd'.fst'.prod labels)

theorem annotate_poly :
    ComputableInPolyTime (fun p : WeightedQuery × List RawFactor => annotate p.1 p.2)
      (encPair W RFS) Fs := by
  let i := encPair W RFS
  let p := fst i Point
  let common := (CoverFrontier.nextName_poly.comp p.fst'.fst'.fst').prod (stride_poly.comp p.snd')
  exact mapWithInput (f := fun (p : WeightedQuery × List RawFactor) x =>
      named (CoverFrontier.nextName p.1.1.1) (stride p.2) x)
    ((zipIdx RF).comp (snd W RFS)) (named_poly.comp (common.prod (snd i Point)))

theorem compile_poly : ComputableInPolyTime (fun p : WeightedQuery × Names => compile p.1 p.2) R OFs :=
  optionMapWithInput (f := fun (p : WeightedQuery × Names) fs => annotate p.1 fs) raw_poly
    (annotate_poly.comp ((fst R RFS).fst'.prod (snd R RFS)))

private theorem allRows_poly : ComputableInPolyTime allRows Fs Ls := by
  change ComputableInPolyTime (fun fs : Bundle => fs.flatMap (fun f => f.2.2)) Fs Ls
  exact flatMapWithInput (f := fun (_ : Bundle) f => f.2.2) (id' (encIn := Fs)) (snd Fs F).snd'.snd'

private theorem graph_poly : ComputableInPolyTime graph Fs Es := by
  change ComputableInPolyTime (fun fs : Bundle => fs.flatMap (fun f => CoverFrontier.gadget f.2.2)) Fs Es
  have block : ComputableInPolyTime (fun p : Bundle × Factor => CoverFrontier.gadget p.2.2.2)
      (encPair Fs F) Es := CoverFrontier.gadget_poly.comp (snd Fs F).snd'.snd'
  exact flatMapWithInput (f := fun (_ : Bundle) f => CoverFrontier.gadget f.2.2) (id' (encIn := Fs)) block

private theorem baseline_poly : ComputableInPolyTime baseline Fs N :=
  binary_sum.comp (map (snd Ns (encPair N Ls)).fst')

private theorem savingsMass_poly : ComputableInPolyTime savingsMass Fs N :=
  binary_sum.comp (map (CoverFrontier.sumGains_poly.comp (snd Ns (encPair N Ls)).snd'))

private theorem retable_poly : ComputableInPolyTime
    (fun p : Edges × NamedChoices => CoverFrontier.retable p.1 p.2) (encPair Es Ls) Es := by
  let row := (fst N C).prod (snd N C).snd'
  exact listAppend' ((map row).comp (snd Es Ls)) (fst Es Ls)

theorem rewrite_poly : ComputableInPolyTime
    (fun p : (WeightedQuery × Names) × Bundle => rewrite p.1.1 p.1.2 p.2) (encPair R Fs) W := by
  let ctx := fst R Fs
  let fs := snd R Fs
  let exterior := Components.drop_poly.comp (ctx.fst'.fst'.fst'.prod ctx.snd')
  let table := retable_poly.comp (ctx.fst'.fst'.snd'.prod (allRows_poly.comp fs))
  let budget := binary_sub' (binary_add' ctx.fst'.snd' (savingsMass_poly.comp fs)) (baseline_poly.comp fs)
  exact ((listAppend' exterior (graph_poly.comp fs)).prod table).prod budget

attribute [local irreducible] rewrite

theorem emit_poly : ComputableInPolyTime
    (fun p : (WeightedQuery × Names) × Bundle => emit p.1.1 p.1.2 p.2) (encPair R Fs) W := by
  let ctx := fst R Fs
  let fs := snd R Fs
  let enough := binary_le' (baseline_poly.comp fs) (binary_add' ctx.fst'.snd' (savingsMass_poly.comp fs))
  exact (enough.ite rewrite_poly (const WeightedTwins.rejected)).of_enc_eq (fun p => by simp [emit])

attribute [local irreducible] compile emit

theorem offer_poly : ComputableInPolyTime (fun p : WeightedQuery × Names => offer p.1 p.2) R (encOption W) := by
  let q := fst W Ns
  let xs := snd W Ns
  let clean := q.prod ((AutarkyProfile.dedup_poly N).comp xs)
  let active := CoverFrontier.contained_poly.comp (xs.prod (vertices_poly.comp q.fst'.fst'))
  let small := unary_lt' ((length_list L).comp (allRows_poly.comp (snd R Fs)))
    ((length_list N).comp (fst R Fs).snd')
  let someResult := (optionSome W).comp emit_poly
  have use : ComputableInPolyTime (fun p : (WeightedQuery × Names) × Bundle =>
      if (allRows p.2).length < p.1.2.length then some (emit p.1.1 p.1.2 p.2) else none)
      (encPair R Fs) (encOption W) := by
    apply (small.ite someResult (const none)).of_enc_eq
    intro p
    by_cases fit : (allRows p.2).length < p.1.2.length <;> simp [fit]
  let run := optionElimWithInput
    (body := fun (p : WeightedQuery × Names) fs =>
      if (allRows fs).length < p.2.length then some (emit p.1 p.2 fs) else none)
    compile_poly (const none) use
  exact ((active.ite run (const none)).comp clean).of_enc_eq (fun p => by
    cases h : compile p.1 p.2.dedup <;> simp [offer,h])

theorem pickRegion_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Names => pickRegion p.1 p.2) R Ns := by
  let names := vertices_poly.comp (fst W Ns).fst'.fst'
  let blocked := contains (fst R N).snd' (snd R N)
  exact filterWithInput (test := fun (p : WeightedQuery × Names) x => !p.2.contains x)
    names (bool_not.comp blocked)

private theorem atBoundary_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Names => atBoundary p.1 p.2) R (encOption W) :=
  offer_poly.comp ((fst W Ns).prod pickRegion_poly)

theorem discover_poly (width : Nat) : ComputableInPolyTime (discover width) W (encOption W) :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := atBoundary)
    ((CoverPlateau.regions_poly width).comp (vertices_poly.comp (fst (encPair Es Es) N).fst'))
    atBoundary_poly

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite
