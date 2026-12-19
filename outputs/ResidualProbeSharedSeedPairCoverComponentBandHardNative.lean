import ResidualProbeSharedSeedPairCoverComponentBandHardReduction
import ResidualProbeSharedSeedPairCoverFactoredFixedPaddingNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin readWeight encWeightedQuery)

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev Q := encPair Es N
private abbrev W := encWeightedQuery

theorem keep_poly (m : Nat) : ComputableInPolyTime (keep m) E B := by
  let x := fst N N
  let y := snd N N
  let hub := binary_lt' x (const (2*m))
  let high := bool_and' (binary_le' (const (bankSize m)) y) (binary_lt' y (const (2*bankSize m)))
  let allowed := beq (binary_lt' x (const m)) (binary_lt' y (const (bankSize m+m)))
  exact ((bool_and' hub high).ite allowed (const true)).of_enc_eq (fun e => by
    by_cases h : e.1 < 2*m <;> by_cases lo : bankSize m ≤ e.2 <;> by_cases hi : e.2 < 2*bankSize m <;>
      by_cases a : e.1 < m <;> by_cases b : e.2 < bankSize m+m <;> simp [keep,h,lo,hi,a,b])

theorem graph_poly (m : Nat) : ComputableInPolyTime (graph m) Es Es :=
  (listAppend' ((filter (keep_poly m)).comp (FixedPadding.graph_poly (paddingWidth m)))
    (const (cross m))).of_enc_eq (fun _ => rfl)

theorem normalized_poly : ComputableInPolyTime normalized Q N := by
  let budget := snd Es N
  let count := unary_to_binary.comp ((length_list N).comp (vertices_poly.comp (fst Es N)))
  exact ((binary_le' budget count).ite budget count).of_enc_eq (fun q => by
    by_cases fits : q.2 ≤ (vertices q.1).length
    · simp [normalized,fits]
    · simp [normalized,fits,Nat.min_eq_right (Nat.le_of_not_ge fits)])

theorem hard_query_poly (cap width : Nat) : ComputableInPolyTime (hardQuery cap width) Q W := by
  let m := scale cap width
  let output := (graph_poly m).comp (fst Es N)
  let shift := binary_add' normalized_poly (const (bankSize m))
  exact (TriangleFreeHard.unit_poly.comp (output.prod shift)).of_enc_eq (fun _ => rfl)

def Declined (cap width : Nat) (q : WeightedQuery) : Prop :=
  Combined.portfolio cap width q = none ∧ ∀ x ∈ vertices q.1.1, readWeight q.1.2 x = 1

def DeclinedCover (cap width : Nat) : Set WeightedQuery :=
  {q | Declined cap width q ∧ weightedWithin q}

theorem hard_declined (cap width : Nat) (q : FixedPadding.Query) : Declined cap width (hardQuery cap width q) :=
  ⟨(hard_stalls cap width q).2, fun _ => TriangleFreeHard.unit_weight (q :=
    (graph (scale cap width) q.1,normalized q+bankSize (scale cap width)))⟩

theorem vertex_cover_to_declined (cap width : Nat) :
    PolyTimeReducible encVertexCoverInstance W VertexCover (DeclinedCover cap width) := by
  let reduce := DoubleCover.Tie.FixedPoint.reduce
  refine ⟨hardQuery cap width ∘ reduce,(hard_query_poly cap width).comp DoubleCover.Tie.FixedPoint.reduce_poly,?_⟩
  intro q
  have yes := (hard_exact cap width (reduce q)).trans (DoubleCover.Tie.FixedPoint.reduce_correct q)
  exact yes.symm.trans ⟨fun h => ⟨hard_declined cap width _,h⟩,And.right⟩

theorem declined_cover_npHard (cap width : Nat) : NPHard W (DeclinedCover cap width) :=
  VertexCover_npComplete.2.trans (vertex_cover_to_declined cap width)

theorem P_eq_NP_of_declined_solver (cap width : Nat) (ask : WeightedQuery → Bool)
    (time : ComputableInPolyTime ask W B)
    (correct : ∀ q, Declined cap width q → (ask q = true ↔ weightedWithin q))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  let reduce := DoubleCover.Tie.FixedPoint.reduce
  refine ⟨ask ∘ hardQuery cap width ∘ reduce,
    time.comp ((hard_query_poly cap width).comp DoubleCover.Tie.FixedPoint.reduce_poly),?_⟩
  intro q
  exact ((correct _ (hard_declined cap width (reduce q))).trans
    ((hard_exact cap width (reduce q)).trans (DoubleCover.Tie.FixedPoint.reduce_correct q))).symm

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard
