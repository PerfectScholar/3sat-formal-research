import ResidualProbeSharedSeedPairCoverRookComponentPrice
import ResidualProbeSharedSeedPairCoverRookCliqueCutNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookComponentPrice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (listScore_poly minFold_poly)
open RookCliqueCut (choices_poly outside_poly paid_poly clip_poly loopFree_poly prepare_poly clique_poly cuts_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev L := encList (encPair N E)
private abbrev O := encOption N
private abbrev X := encPair Es Es
private abbrev W := encPair X N
private abbrev T := encPair X (encPair Ns L)

set_option maxHeartbeats 1650000

attribute [local irreducible] RookLayout.total RookLayout.optimum RookLayout.dense

theorem layout_price_poly : ComputableInPolyTime (fun p : Edges × RookLayout.Layout => layoutPrice p.1 p.2)
    (encPair Es L) N := by
  let data : ComputableInPolyTime (fun p : Edges × RookLayout.Layout => (p.1,RookLayout.dense p.2))
      (encPair Es L) (encPair Es L) := (fst Es L).prod (RookLayout.dense_poly.comp (snd Es L))
  have total := RookLayout.total_poly.comp data
  have saved := RookLayout.optimum_poly.comp data
  exact binary_sub' total saved

private theorem full_price_poly : ComputableInPolyTime fullPrice X N :=
  listScore_poly.comp ((snd Es Es).prod (vertices_poly.comp (fst Es Es)))

attribute [local irreducible] layoutPrice fullPrice RookCliqueCut.paid RookCliqueCut.outside
  RookCliqueCut.loopFree RookCliqueCut.clip

theorem branch_price_poly : ComputableInPolyTime
    (fun p : (Input × List Nat × RookLayout.Layout) × Option Nat => branchPrice p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair T O) N := by
  let ctx := fst T O
  let omitted := snd T O
  let g := ctx.fst'.fst'
  let weights := ctx.fst'.snd'
  let cut := ctx.snd'.fst'
  let layout := ctx.snd'.snd'
  let forced := outside_poly.comp ((g.prod cut).prod omitted)
  let charges := paid_poly.comp ((cut.prod forced).prod omitted)
  let fixed := listScore_poly.comp (weights.prod charges)
  let residual := layout_price_poly.comp (weights.prod (clip_poly.comp (layout.prod forced)))
  exact (loopFree_poly.comp (g.prod omitted)).ite (binary_add' fixed residual)
    (full_price_poly.comp ctx.fst')

attribute [local irreducible] branchPrice RookCliqueCut.prepare

theorem replay_poly : ComputableInPolyTime (fun p : Input × List Nat × RookLayout.Layout => replay p.1 p.2.1 p.2.2) T N := by
  let states := choices_poly.comp (snd X (encPair Ns L)).fst'
  let quotes := mapWithInput (f := fun (p : Input × List Nat × RookLayout.Layout) omitted =>
    branchPrice p.1 p.2.1 p.2.2 omitted) states branch_price_poly
  exact minFold_poly.comp (quotes.prod (full_price_poly.comp (fst X (encPair Ns L))))

attribute [local irreducible] replay

theorem quote_poly : ComputableInPolyTime (fun p : Input × List Nat => quote p.1 p.2) (encPair X Ns) O := by
  let req := encPair X Ns
  let ctx := fst req L
  let graphCut := (fst X Ns).fst'.prod (snd X Ns)
  let found := prepare_poly.comp (Components.drop_poly.comp graphCut)
  let data := ctx.fst'.prod (ctx.snd'.prod (snd req L))
  let plan := optionMapWithInput (f := fun (p : Input × List Nat) cs => replay p.1 p.2 cs)
    found (replay_poly.comp data)
  exact (clique_poly.comp graphCut).ite plan (const none)

theorem local_minimum_poly : ComputableInPolyTime localMinimum X O :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := quote) (cuts_poly.comp (fst Es Es)) quote_poly

theorem sum_binary_poly : ComputableInPolyTime Components.sumCosts (encList O) O := by
  let enc := encList O
  let val := optionGetDWithInput (id' (encIn := O)) (const (0 : Nat))
  have isNone : ComputableInPolyTime Option.isNone O B :=
    (bool_not.comp (optionIsSome (id' (encIn := O)))).of_enc_eq (fun p => by cases p <;> rfl)
  let fails := anyWithInput (test := fun (_ : List (Option Nat)) n => n.isNone)
    (id' (encIn := enc)) (isNone.comp (snd enc O))
  exact fails.ite (const none) ((optionSome N).comp (binary_sum.comp (map val)))

theorem minimum_poly : ComputableInPolyTime minimum X O := by
  let ctx := fst X Es
  let groups := Components.split_poly.comp (fst Es Es)
  let costs := local_minimum_poly.comp ((snd X Es).prod ctx.snd')
  exact sum_binary_poly.comp (mapWithInput (f := fun (p : Input) g => localMinimum (g,p.2)) groups costs)

theorem solve_poly : ComputableInPolyTime solve W (encOption B) := by
  let check := binary_le' (snd W N) (fst W N).snd'
  exact optionMapWithInput (f := fun (q : WeightedQuery) n => decide (n ≤ q.2))
    (minimum_poly.comp (fst X N)) check

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => RookCliqueCut.portfolio k cap width q)

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (h : portfolio k cap width q = some b) : b = true ↔ weightedWithin q := by
  cases new : solve q with
  | none => exact RookCliqueCut.portfolio_exact (by simpa [portfolio,new] using h)
  | some a =>
    have value : a = b := by simpa [portfolio,new] using h
    exact value ▸ solve_exact new

theorem portfolio_preserves {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (prior : RookCliqueCut.portfolio k cap width q = some b) : portfolio k cap width q = some b := by
  cases new : solve q with
  | none => simpa [portfolio,new] using prior
  | some a =>
    have equal := Bool.eq_iff_iff.mpr ((solve_exact new).trans (RookCliqueCut.portfolio_exact prior).symm)
    simp [portfolio,new,equal]

attribute [local irreducible] solve RookCliqueCut.portfolio

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W (encOption B) := by
  have eval := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) solve_poly
    (RookCliqueCut.portfolio_poly k cap width) ((optionSome B).comp (snd W B))
  exact eval.of_enc_eq (fun q => by cases h : solve q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookComponentPrice
