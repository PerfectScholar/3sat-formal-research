import ResidualProbeSharedSeedPairCoverRookDemandShared
import ResidualProbeSharedSeedPairCoverRookNestedCutNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandShared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (listScore_poly minFold_poly)
open RookDemandQuotient (key keys prices least merge compact)
open RookNestedCut (CoverInput Plan replay)
open RookCliqueCut (choices_poly outside_poly paid_poly loopFree_poly clique_poly cuts_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev L := encList (encPair N E)
private abbrev P := encList (encPair Es (encPair Ns L))
private abbrev O := encOption N
private abbrev I := encPair Es Es
private abbrev W := encPair I N
private abbrev R := encPair Ns N
private abbrev Rs := encList R
private abbrev Req := encPair I Ns
private abbrev T := encPair I (encPair Ns P)

set_option maxHeartbeats 1950000

theorem key_poly : ComputableInPolyTime (fun p : List Nat × List Nat => key p.1 p.2)
    (encPair Ns Ns) Ns := by
  let v := snd (encPair Ns Ns) N
  let ctx := fst (encPair Ns Ns) N
  exact filterWithInput (test := fun (p : List Nat × List Nat) v => p.2.contains v)
    (fst Ns Ns) (contains ctx.snd' v)

theorem normalize_poly : ComputableInPolyTime (fun p : List Nat × DemandTable => RookDemandQuotient.normalize p.1 p.2)
    (encPair Ns Rs) Rs := by
  let ctx := fst (encPair Ns Rs) R
  let row := snd (encPair Ns Rs) R
  let projected := key_poly.comp (ctx.fst'.prod row.fst')
  exact mapWithInput (f := fun (p : List Nat × DemandTable) (r : DemandRow) => (key p.1 r.1,r.2)) (snd Ns Rs)
    (projected.prod row.snd')

theorem keys_poly : ComputableInPolyTime keys Rs (encList Ns) :=
  (AutarkyProfile.dedup_poly Ns).comp (map (fst Ns N))

private theorem prices_poly : ComputableInPolyTime (fun p : DemandTable × List Nat => prices p.1 p.2)
    (encPair Rs Ns) Ns := by
  let ctx := fst (encPair Rs Ns) R
  let row := snd (encPair Rs Ns) R
  exact (map (snd Ns N)).comp (filterWithInput
    (test := fun (p : DemandTable × List Nat) r => r.1 == p.2) (fst Rs Ns) (beq row.fst' ctx.snd'))

private theorem head_poly : ComputableInPolyTime (fun ns : List Nat => ns.headD 0) Ns N := by
  exact (listGetDWithInput (id' (encIn := Ns)) (const (encOut := U) 0) 0).of_enc_eq
    (fun ns => by cases ns <;> rfl)

private theorem least_poly : ComputableInPolyTime (fun p : DemandTable × List Nat => least p.1 p.2)
    (encPair Rs Ns) N :=
  minFold_poly.comp (prices_poly.prod (head_poly.comp prices_poly))

theorem merge_poly : ComputableInPolyTime merge Rs Rs := by
  exact mapWithInput (f := fun (rows : DemandTable) k => (k,least rows k)) keys_poly
    ((snd Rs Ns).prod least_poly)

theorem compact_poly : ComputableInPolyTime (fun p : List Nat × DemandTable => compact p.1 p.2)
    (encPair Ns Rs) Rs :=
  merge_poly.comp normalize_poly

private theorem charge_poly : ComputableInPolyTime
    (fun p : (CoverInput × List Nat) × Option Nat => charge p.1.1 p.1.2 p.2) (encPair Req O) R := by
  let ctx := fst Req O
  let omitted := snd Req O
  let g := ctx.fst'.fst'
  let weights := ctx.fst'.snd'
  let cut := ctx.snd'
  let forced := outside_poly.comp ((g.prod cut).prod omitted)
  let names := paid_poly.comp ((cut.prod forced).prod omitted)
  exact forced.prod (listScore_poly.comp (weights.prod names))

private theorem raw_poly : ComputableInPolyTime (fun p : CoverInput × List Nat => raw p.1 p.2) Req Rs := by
  let ctx := fst Req O
  let omitted := snd Req O
  let legal := loopFree_poly.comp (ctx.fst'.fst'.prod omitted)
  let states := filterWithInput (test := fun (p : CoverInput × List Nat) omitted => RookCliqueCut.loopFree p.1.1 omitted)
    (choices_poly.comp (snd I Ns)) legal
  exact mapWithInput (f := fun (p : CoverInput × List Nat) omitted => charge p.1 p.2 omitted) states charge_poly

private theorem visible_poly : ComputableInPolyTime (fun p : Edges × List Nat => visible p.1 p.2)
    (encPair Es Ns) Ns :=
  vertices_poly.comp Components.drop_poly

theorem offers_poly : ComputableInPolyTime (fun p : CoverInput × List Nat => offers p.1 p.2) Req Rs :=
  compact_poly.comp ((visible_poly.comp ((fst I Ns).fst'.prod (snd I Ns))).prod raw_poly)

private abbrev S := encPair P (encPair Es (encPair Rs N))

attribute [local irreducible] RookNestedCut.replay RookNestedCut.compile

theorem settle_poly : ComputableInPolyTime (fun p : Plan × Edges × DemandTable × Nat =>
    settle p.1 p.2.1 p.2.2.1 p.2.2.2) S N := by
  let ctx := fst S R
  let row := snd S R
  let data := ctx.fst'.prod (ctx.snd'.fst'.prod row.fst')
  let price := binary_add' row.snd' (RookNestedCut.replay_poly.comp data)
  let all := mapWithInput (f := fun (p : Plan × Edges × DemandTable × Nat) r => r.2 + replay p.1 p.2.1 r.1)
    (snd P (encPair Es (encPair Rs N))).snd'.fst' price
  exact minFold_poly.comp (all.prod (snd P (encPair Es (encPair Rs N))).snd'.snd')

private theorem full_price_poly : ComputableInPolyTime RookComponentPrice.fullPrice I N :=
  listScore_poly.comp ((snd Es Es).prod (vertices_poly.comp (fst Es Es)))

attribute [local irreducible] settle RookComponentPrice.fullPrice offers

theorem at_cut_poly : ComputableInPolyTime (fun p : CoverInput × List Nat × Plan => atCut p.1 p.2.1 p.2.2)
    T N := by
  let input := fst I (encPair Ns P)
  let extra := snd I (encPair Ns P)
  let rows := offers_poly.comp (input.prod extra.fst')
  exact settle_poly.comp (extra.snd'.prod (input.snd'.prod (rows.prod (full_price_poly.comp input))))

attribute [local irreducible] atCut

theorem quote_poly : ComputableInPolyTime (fun p : CoverInput × List Nat => quote p.1 p.2) Req O := by
  let ctx := fst Req P
  let graphCut := (fst I Ns).fst'.prod (snd I Ns)
  let prepared := RookNestedCut.compile_poly.comp (Components.drop_poly.comp graphCut)
  let data := ctx.fst'.prod (ctx.snd'.prod (snd Req P))
  let found := optionMapWithInput (f := fun (p : CoverInput × List Nat) ps => atCut p.1 p.2 ps)
    prepared (at_cut_poly.comp data)
  exact (clique_poly.comp graphCut).ite found (const none)

theorem minimum_poly : ComputableInPolyTime minimum I O :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := quote) (cuts_poly.comp (fst Es Es)) quote_poly

theorem solve_poly : ComputableInPolyTime solve W (encOption B) :=
  optionMapWithInput (f := fun (q : WeightedQuery) n => decide (n ≤ q.2))
    (minimum_poly.comp (fst I N)) (binary_le' (snd W N) (fst W N).snd')

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => RookComponentPrice.portfolio k cap width q)

theorem portfolio_eq (k cap width : Nat) (q : WeightedQuery) :
    portfolio k cap width q = RookNestedCut.portfolio k cap width q := by
  simp only [portfolio,RookNestedCut.portfolio,solve_eq]

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (h : portfolio k cap width q = some b) : b = true ↔ weightedWithin q :=
  RookNestedCut.portfolio_exact ((portfolio_eq k cap width q).symm.trans h)

attribute [local irreducible] solve RookComponentPrice.portfolio

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W (encOption B) := by
  have result := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) solve_poly
    (RookComponentPrice.portfolio_poly k cap width) ((optionSome B).comp (snd W B))
  exact result.of_enc_eq (fun q => by cases h : solve q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandShared
