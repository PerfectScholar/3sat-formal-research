import ResidualProbeSharedSeedPairCoverRookNestedCut
import ResidualProbeSharedSeedPairCoverRookComponentPriceNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookNestedCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (listScore_poly minFold_poly)
open RookCliqueCut (choices_poly cuts_poly clique_poly prepare_poly outside_poly paid_poly loopFree_poly clip_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev L := encList (encPair N E)
private abbrev O := encOption N
private abbrev I := encPair Es Es
private abbrev W := encPair I N
private abbrev C := encPair Es (encPair Ns L)
private abbrev OC := encOption C
private abbrev P := encList C
private abbrev OP := encOption P
private abbrev D := encPair Es Ns
private abbrev Replay := encPair P (encPair Es Ns)
private abbrev T := encPair I (encPair Ns P)

set_option maxHeartbeats 1700000

attribute [local irreducible] RookCliqueCut.prepare RookComponentPrice.replay

theorem offer_poly : ComputableInPolyTime (fun p : Edges × List Nat => offer p.1 p.2) D OC := by
  let found := prepare_poly.comp Components.drop_poly
  let context := fst D L
  let planned := optionMapWithInput (f := fun (p : Edges × List Nat) cs => (p.1,p.2,cs))
    found (context.fst'.prod (context.snd'.prod (snd D L)))
  exact clique_poly.ite planned (const none)

theorem compile_one_poly : ComputableInPolyTime compileOne Es OC :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := offer) cuts_poly offer_poly

private theorem pack_poly : ComputableInPolyTime pack (encList OC) OP := by
  let enc := encList OC
  have absent : ComputableInPolyTime Option.isNone OC B :=
    (bool_not.comp (optionIsSome (id' (encIn := OC)))).of_enc_eq (fun p => by cases p <;> rfl)
  let failed := anyWithInput (test := fun (_ : List (Option ComponentPlan)) v => v.isNone)
    (id' (encIn := enc)) (absent.comp (snd enc OC))
  let payload := optionGetDWithInput (id' (encIn := OC)) (const (([],[],[]) : ComponentPlan))
  exact failed.ite (const none) ((optionSome P).comp (map payload))

theorem compile_poly : ComputableInPolyTime compile Es OP :=
  pack_poly.comp ((map compile_one_poly).comp Components.split_poly)

theorem trim_poly : ComputableInPolyTime (fun p : List Nat × List Nat => trim p.1 p.2) (encPair Ns Ns) Ns := by
  let x := snd (encPair Ns Ns) N
  let ctx := fst (encPair Ns Ns) N
  exact filterWithInput (test := fun (p : List Nat × List Nat) x => !p.2.contains x)
    (fst Ns Ns) (bool_not.comp (contains ctx.snd' x))

attribute [local irreducible] trim RookCliqueCut.clip

theorem component_price_poly : ComputableInPolyTime
    (fun p : ComponentPlan × Edges × List Nat => componentPrice p.1 p.2.1 p.2.2)
    (encPair C (encPair Es Ns)) N := by
  let plan := fst C (encPair Es Ns)
  let inputs := snd C (encPair Es Ns)
  let g := Components.drop_poly.comp (plan.fst'.prod inputs.snd')
  let cut := trim_poly.comp (plan.snd'.fst'.prod inputs.snd')
  let cs := clip_poly.comp (plan.snd'.snd'.prod inputs.snd')
  exact RookComponentPrice.replay_poly.comp ((g.prod inputs.fst').prod (cut.prod cs))

attribute [local irreducible] componentPrice

theorem replay_poly : ComputableInPolyTime (fun p : Plan × Edges × List Nat => replay p.1 p.2.1 p.2.2) Replay N := by
  let item := snd Replay C
  let env := (fst Replay C).snd'
  let price := component_price_poly.comp (item.prod env)
  exact binary_sum.comp
    (mapWithInput (f := fun (p : Plan × Edges × List Nat) item => componentPrice item p.2.1 p.2.2)
      (fst P (encPair Es Ns)) price)

private theorem full_price_poly : ComputableInPolyTime RookComponentPrice.fullPrice I N :=
  listScore_poly.comp ((snd Es Es).prod (vertices_poly.comp (fst Es Es)))

attribute [local irreducible] replay RookCliqueCut.paid RookCliqueCut.outside RookCliqueCut.loopFree RookComponentPrice.fullPrice

theorem branch_price_poly : ComputableInPolyTime (fun p : (CoverInput × List Nat × Plan) × Option Nat =>
    branchPrice p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair T O) N := by
  let ctx := fst T O
  let omitted := snd T O
  let g := ctx.fst'.fst'
  let weights := ctx.fst'.snd'
  let cut := ctx.snd'.fst'
  let plan := ctx.snd'.snd'
  let forced := outside_poly.comp ((g.prod cut).prod omitted)
  let fixed := listScore_poly.comp (weights.prod (paid_poly.comp ((cut.prod forced).prod omitted)))
  let residual := replay_poly.comp (plan.prod (weights.prod forced))
  exact (loopFree_poly.comp (g.prod omitted)).ite (binary_add' fixed residual) (full_price_poly.comp ctx.fst')

attribute [local irreducible] branchPrice compile

theorem at_cut_poly : ComputableInPolyTime (fun p : CoverInput × List Nat × Plan => atCut p.1 p.2.1 p.2.2) T N := by
  let states := choices_poly.comp (snd I (encPair Ns P)).fst'
  let prices := mapWithInput (f := fun (p : CoverInput × List Nat × Plan) a => branchPrice p.1 p.2.1 p.2.2 a)
    states branch_price_poly
  exact minFold_poly.comp (prices.prod (full_price_poly.comp (fst I (encPair Ns P))))

attribute [local irreducible] atCut

theorem quote_poly : ComputableInPolyTime (fun p : CoverInput × List Nat => quote p.1 p.2) (encPair I Ns) O := by
  let req := encPair I Ns
  let ctx := fst req P
  let graphCut := (fst I Ns).fst'.prod (snd I Ns)
  let plan := compile_poly.comp (Components.drop_poly.comp graphCut)
  let env := ctx.fst'.prod (ctx.snd'.prod (snd req P))
  let priced := optionMapWithInput (f := fun (p : CoverInput × List Nat) ps => atCut p.1 p.2 ps)
    plan (at_cut_poly.comp env)
  exact (clique_poly.comp graphCut).ite priced (const none)

theorem minimum_poly : ComputableInPolyTime minimum I O :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := quote) (cuts_poly.comp (fst Es Es)) quote_poly

theorem solve_poly : ComputableInPolyTime solve W (encOption B) := by
  exact optionMapWithInput (f := fun (q : WeightedQuery) n => decide (n ≤ q.2))
    (minimum_poly.comp (fst I N)) (binary_le' (snd W N) (fst W N).snd')

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => RookComponentPrice.portfolio k cap width q)

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (h : portfolio k cap width q = some b) : b = true ↔ weightedWithin q := by
  cases solved : solve q with
  | none => exact RookComponentPrice.portfolio_exact (by simpa [portfolio,solved] using h)
  | some a =>
    have equal : a = b := by simpa [portfolio,solved] using h
    exact equal ▸ solve_exact solved

theorem portfolio_preserves {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (old : RookComponentPrice.portfolio k cap width q = some b) : portfolio k cap width q = some b := by
  cases solved : solve q with
  | none => simpa [portfolio,solved] using old
  | some a =>
    have equal := Bool.eq_iff_iff.mpr ((solve_exact solved).trans (RookComponentPrice.portfolio_exact old).symm)
    simp [portfolio,solved,equal]

attribute [local irreducible] solve RookComponentPrice.portfolio

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W (encOption B) := by
  have branch := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) solve_poly
    (RookComponentPrice.portfolio_poly k cap width) ((optionSome B).comp (snd W B))
  exact branch.of_enc_eq (fun q => by cases h : solve q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookNestedCut
