import ResidualProbeSharedSeedPairCoverThresholdClosure
import ResidualProbeSharedSeedPairCoverFactoredFixedPaddingNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.Threshold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)
open FixedPadding (forcedVertices commitPeel peel)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev W := encWeightedQuery
private abbrev OW := encOption W
private abbrev OB := encOption B

set_option maxHeartbeats 1250000

private theorem unchanged_caps {q : WeightedQuery} {n g t b : Nat} (h : Caps q n g t b) :
    Caps q n g (t+n) (b+wordGrowth n) :=
  ⟨h.vertices,h.graph,h.table.trans (Nat.le_add_right ..),
    h.words.mono (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))⟩

theorem peel_caps {q : WeightedQuery} {n edges rows bits : Nat}
    (live : 1 ≤ n) (room : n*n ≤ edges) (h : Caps q n edges rows bits) :
    Caps (peel q) n edges (rows+n) (bits+wordGrowth n) := by
  unfold peel commitPeel
  dsimp only
  split
  next =>
    let reduced := Pivot.drop q.1.1 (forcedVertices q)
    let cost := CoverPlateau.listScore q.1.2 (forcedVertices q)
    have sub : reduced ⊆ q.1.1 := fun _ e => (Pivot.drop_iff.mp e).1
    have outside : (vertices reduced).toFinset ⊆ (vertices q.1.1).toFinset :=
      fun _ x => List.mem_toFinset.mpr (Pivot.vertices_mono sub (List.mem_toFinset.mp x))
    have count := Finset.card_le_card outside
    have newCount : (vertices reduced).toFinset.card = (vertices reduced).length :=
      List.toFinset_card_of_nodup (List.nodup_dedup _)
    have oldCount : (vertices q.1.1).toFinset.card = (vertices q.1.1).length :=
      List.toFinset_card_of_nodup (List.nodup_dedup _)
    rw [newCount,oldCount] at count
    have keepEdges : reduced.length ≤ q.1.1.length := List.length_filter_le ..
    have words : Words ((reduced,q.1.2),q.2-cost) (2^bits) :=
      ⟨fun e he => h.words.graph e (sub he),h.words.weights,(Nat.sub_le ..).trans_lt h.words.budget⟩
    exact unchanged_caps ⟨count.trans h.vertices,keepEdges.trans h.graph,h.table,words⟩
  next =>
    have graphRoom : 1 ≤ edges := (Nat.mul_le_mul live live).trans room
    have growth : 1 ≤ bits+wordGrowth n := by unfold wordGrowth; omega
    have cap : 1 < 2^(bits+wordGrowth n) :=
      (show 1 < 2^1 by decide).trans_le (Nat.pow_le_pow_right (by decide) growth)
    have zero : 0 < 2^(bits+wordGrowth n) := Nat.zero_lt_of_lt cap
    refine ⟨live,graphRoom,live.trans (Nat.le_add_left ..),?_⟩
    exact ⟨by simp [WeightedTwins.rejected,zero],by simp [WeightedTwins.rejected,zero,cap],zero⟩

theorem tick_caps {q : WeightedQuery} {width n edges rows bits : Nat}
    (live : 1 ≤ n) (room : n*n ≤ edges) (h : Caps q n edges rows bits) :
    Caps (tick width q) n edges (rows+n) (bits+wordGrowth n) := by
  cases found : step width q with
  | none => simpa [tick,Schedule.tick,found] using unchanged_caps h
  | some next =>
    rw [show tick width q = next by simp [tick,Schedule.tick,found]]
    rcases step_source found with ⟨_,_,rfl⟩ | old
    · exact peel_caps live room h
    · simpa [Closure.tick,old] using Closure.tick_caps (width := width) live room h

theorem state_bits (width : Nat) (q : WeightedQuery) (i : Nat) (within : i ≤ fuel q) :
    (W ((tick width)^[i] q)).length ≤ 6*(rowLimit q)*(6*(bitLimit q)+3)+3+bitLimit q :=
  state_bits_of (advance := tick width) (tick_caps (width := width)) q i within

attribute [local irreducible] forcedVertices commitPeel Partial.discover tidy

theorem step_poly (width : Nat) : ComputableInPolyTime (step width) W OW := by
  let rejected := decide_eq' (id' (encIn := W)) (const (encOut := W) WeightedTwins.rejected)
  let q := fst W Ns
  let forced := snd W Ns
  let noneForced := (listIsEmpty' N).comp forced
  let settle := (optionSome W).comp FixedPadding.commitPeel_poly
  let search := (boundary_poly width).comp q
  let select := noneForced.ite search settle
  exact (rejected.ite (const none) (select.comp (id'.prod FixedPadding.forcedVertices_poly))).of_enc_eq
    (fun q => by
      by_cases terminal : q = WeightedTwins.rejected
      · simp [step,terminal]
      · simp [step,terminal]
        rfl)

theorem close_poly (width : Nat) : ComputableInPolyTime (close width) W W :=
  close_poly_of (step_poly width) tick_caps

def solve (width : Nat) (q : WeightedQuery) : Option Bool := finish (close width q)

theorem solve_exact {width : Nat} {q : WeightedQuery} {b : Bool} (h : solve width q = some b) :
    b = true ↔ weightedWithin q :=
  (finish_exact h).trans (close_exact width q)

theorem solve_poly (width : Nat) : ComputableInPolyTime (solve width) W OB :=
  finish_poly.comp (close_poly width)

def portfolio (width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve width q).orElse (fun _ => Closure.solve width q)

theorem portfolio_exact {width : Nat} {q : WeightedQuery} {b : Bool} (h : portfolio width q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : solve width q with
  | none => exact Closure.solve_exact (by simpa [portfolio,found] using h)
  | some v =>
    have same : v = b := by simpa [portfolio,found] using h
    exact same ▸ solve_exact found

theorem portfolio_preserves {width : Nat} {q : WeightedQuery} {b : Bool} (h : Closure.solve width q = some b) :
    portfolio width q = some b := by
  cases found : solve width q with
  | none => simpa [portfolio,found] using h
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr ((solve_exact found).trans (Closure.solve_exact h).symm)
    simp [portfolio,found,same]

attribute [local irreducible] solve Closure.solve

theorem portfolio_poly (width : Nat) : ComputableInPolyTime (portfolio width) W OB := by
  have main := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) (solve_poly width)
    (Closure.solve_poly width) ((optionSome B).comp (snd W B))
  exact main.of_enc_eq (fun q => by cases h : solve width q <;> simp [portfolio,h])

def vertexCover (width : Nat) (q : VertexCoverInstance) : Option Bool :=
  portfolio width (TwinQuotient.compress (DoubleCover.Tie.FixedPoint.reduce q))

theorem vertexCover_exact {width : Nat} {q : VertexCoverInstance} {b : Bool}
    (h : vertexCover width q = some b) : b = true ↔ q ∈ VertexCover :=
  ((portfolio_exact h).trans (TwinQuotient.compress_exact _)).trans
    (DoubleCover.Tie.FixedPoint.reduce_correct q)

theorem vertexCover_poly (width : Nat) :
    ComputableInPolyTime (vertexCover width) encVertexCoverInstance OB :=
  (portfolio_poly width).comp (TwinQuotient.compress_poly.comp DoubleCover.Tie.FixedPoint.reduce_poly)

theorem P_eq_NP_if_total (width : Nat) (complete : ∀ q, (vertexCover width q).isSome = true)
    {α : Type} (encoding : α ↪ List Bool) : P encoding = NP encoding := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ encoding
  refine ⟨fun q => (vertexCover width q).getD false,
    optionGetDWithInput (vertexCover_poly width) (const false),fun q => ?_⟩
  obtain ⟨b,eq⟩ := Option.isSome_iff_exists.mp (complete q)
  change q ∈ VertexCover ↔ (vertexCover width q).getD false = true
  rw [eq,Option.getD_some]
  exact (vertexCover_exact eq).symm

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.Threshold
