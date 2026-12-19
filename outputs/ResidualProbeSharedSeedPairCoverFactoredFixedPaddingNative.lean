import ResidualProbeSharedSeedPairCoverFactoredFixedPadding
import ResidualProbeSharedSeedPairCoverFactoredClosureNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.FixedPadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin readWeight encWeightedQuery)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
abbrev encQuery := encPair Es N
private abbrev W := encWeightedQuery

set_option maxHeartbeats 1400000

theorem lift_poly (w : Nat) : ComputableInPolyTime (lift w) N N :=
  binary_add' (const (2*size w)) id'

private theorem shifted_poly (w : Nat) : ComputableInPolyTime (shifted w) Es Es :=
  map (((lift_poly w).comp (fst N N)).prod ((lift_poly w).comp (snd N N)))

private theorem targetKeys_poly (w : Nat) : ComputableInPolyTime (targetKeys w) Es Ns :=
  listAppend' (const (List.range' (hubCount w) (2*size w-hubCount w)))
    ((map (lift_poly w)).comp vertices_poly)

private theorem joins_poly (w : Nat) : ComputableInPolyTime (joins w) Es Es := by
  let GH := encPair Es N
  let ctx := fst GH N
  have row := mapWithInput (f := fun (p : Edges × Nat) x => (p.2,x))
    ((targetKeys_poly w).comp (fst Es N)) (ctx.snd'.prod (snd GH N))
  exact flatMapWithInput (f := fun (g : Edges) h => (targetKeys w g).map (h, ·))
    (const (encIn := Es) (encOut := Ns) (List.range (hubCount w))) row

theorem graph_poly (w : Nat) : ComputableInPolyTime (graph w) Es Es :=
  listAppend' (listAppend' (listAppend' (shifted_poly w) (const (arms w))) (const (guards w)))
    (joins_poly w)

private theorem weight_poly (w : Nat) :
    ComputableInPolyTime (fun p : (Edges × Nat) × Nat => weight w p.1.2 p.2) (encPair encQuery N) N := by
  let budget := (fst encQuery N).snd'
  let x := snd encQuery N
  let mate := bool_and' (binary_le' (const (size w)) x) (binary_lt' x (const (2*size w)))
  let heavy := binary_add' budget (const 1)
  exact (mate.ite heavy (const 1)).of_enc_eq (fun z => by
    by_cases first : size w ≤ z.2 <;> by_cases second : z.2 < 2*size w <;> simp [weight,first,second])

theorem weighted_poly (w : Nat) : ComputableInPolyTime (weighted w) encQuery W := by
  let graph := fst Es N
  let budget := snd Es N
  let active := vertices_poly.comp graph
  let labels := snd encQuery N
  let table := mapWithInput (f := fun (p : Edges × Nat) x => (x,weight w p.2 x))
    active (labels.prod (weight_poly w))
  exact (graph.prod table).prod budget

theorem pad_poly (w : Nat) : ComputableInPolyTime (pad w) encQuery W := by
  let graph := (graph_poly w).comp (fst Es N)
  let budget := binary_add' (snd Es N) (const (size w))
  exact (weighted_poly w).comp (graph.prod budget)

theorem heavyVertices_poly : ComputableInPolyTime heavyVertices W Ns := by
  let a := fst W N
  let lookup := WeightedTwins.readWeight_poly.comp (a.fst'.snd'.prod (snd W N))
  exact filterWithInput (test := fun (q : WeightedQuery) x => decide (q.2 < readWeight q.1.2 x))
    (vertices_poly.comp (fst (encPair Es Es) N).fst') (binary_lt' a.snd' lookup)

private theorem heavyNeighbor_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => p.1.2.any (adjacent p.1.1 p.2))
      (encPair (encPair Es Ns) N) B := by
  let X := encPair (encPair Es Ns) N
  let ctx := fst X N
  let g := ctx.fst'.fst'
  let a := ctx.snd'
  let b := snd X N
  exact anyWithInput (test := fun (p : (Edges × List Nat) × Nat) y => adjacent p.1.1 p.2 y)
    (fst (encPair Es Ns) N).snd' (bool_or' (contains g (a.prod b)) (contains g (b.prod a)))

attribute [local irreducible] heavyVertices

theorem neighborsOf_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => neighborsOf p.1 p.2) (encPair Es Ns) Ns :=
  filterWithInput (test := fun (p : Edges × List Nat) x => p.2.any (adjacent p.1 x))
    (vertices_poly.comp (fst Es Ns)) heavyNeighbor_poly

theorem forcedVertices_poly : ComputableInPolyTime forcedVertices W Ns := by
  let g := (fst (encPair Es Es) N).fst'
  exact neighborsOf_poly.comp (g.prod heavyVertices_poly)

attribute [local irreducible] forcedVertices

theorem commitPeel_poly :
    ComputableInPolyTime (fun p : WeightedQuery × List Nat => commitPeel p.1 p.2) (encPair W Ns) W := by
  let input := encPair W Ns
  let q := fst W Ns
  let names := snd W Ns
  let tax := CoverPlateau.listScore_poly.comp (q.fst'.snd'.prod names)
  let payable := binary_le' tax q.snd'
  let residual := Components.drop_poly.comp (q.fst'.fst'.prod names)
  let packet := (residual.prod q.fst'.snd').prod (binary_sub' q.snd' tax)
  have work := (payable.ite packet (const (encIn := input) (encOut := W) WeightedTwins.rejected))
  exact work.of_enc_eq (fun p => by
    by_cases pay : CoverPlateau.listScore p.1.1.2 p.2 ≤ p.1.2 <;> simp [commitPeel,pay] <;> rfl)

attribute [local irreducible] commitPeel

theorem peel_poly : ComputableInPolyTime peel W W :=
  (commitPeel_poly.comp ((id' (encIn := W)).prod forcedVertices_poly)).of_enc_eq (fun _ => rfl)

theorem solve_declines (w : Nat) (q : Query) : solve w (pad w q) = none := by
  have marker : (0,size w) ∈ (pad w q).1.1 := guard_edge (size_pos w)
  have alive : (pad w q).1.1 ≠ [] := fun h => List.not_mem_nil (h ▸ marker)
  have notRejected : pad w q ≠ WeightedTwins.rejected := by
    intro h
    have still : (0,size w) ∈ WeightedTwins.rejected.1.1 := h ▸ marker
    have same := congrArg Prod.snd (List.mem_singleton.mp still)
    dsimp at same
    have := size_pos w
    omega
  unfold solve
  rw [show close w (pad w q) = pad w q from closes_unchanged _ _ _ _]
  simp [finish,notRejected,alive]

def FixedCover (w : Nat) : Set WeightedQuery := {q |
  (∀ x ∈ vertices q.1.1, 0 < readWeight q.1.2 x) ∧ Partial.discover w q = none ∧ weightedWithin q}

theorem vertex_cover_to_fixed (w : Nat) :
    PolyTimeReducible encVertexCoverInstance W VertexCover (FixedCover w) := by
  refine ⟨pad w ∘ DoubleCover.Tie.FixedPoint.reduce,
    (pad_poly w).comp DoubleCover.Tie.FixedPoint.reduce_poly,fun q => ?_⟩
  let source := DoubleCover.Tie.FixedPoint.reduce q
  have exactAnswer := (pad_exact w source).trans (DoubleCover.Tie.FixedPoint.reduce_correct q)
  change q ∈ VertexCover ↔
    (∀ x ∈ vertices (pad w source).1.1, 0 < readWeight (pad w source).1.2 x) ∧
      Partial.discover w (pad w source) = none ∧ weightedWithin (pad w source)
  exact exactAnswer.symm.trans ⟨fun yes => ⟨positive_weights w source,
    boundary_search_refuses w _ _ _,yes⟩,fun h => h.2.2⟩

theorem fixed_cover_npHard (w : Nat) : NPHard W (FixedCover w) :=
  VertexCover_npComplete.2.trans (vertex_cover_to_fixed w)

theorem P_eq_NP_of_fixed_solver (w : Nat) (decideCover : WeightedQuery → Bool)
    (time : ComputableInPolyTime decideCover W B)
    (correct : ∀ q, (∀ x ∈ vertices q.1.1, 0 < readWeight q.1.2 x) → Partial.discover w q = none →
      (decideCover q = true ↔ weightedWithin q))
    {α : Type} (encoding : α ↪ List Bool) : P encoding = NP encoding := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ encoding
  refine ⟨decideCover ∘ pad w ∘ DoubleCover.Tie.FixedPoint.reduce,
    time.comp ((pad_poly w).comp DoubleCover.Tie.FixedPoint.reduce_poly),fun q => ?_⟩
  let src := DoubleCover.Tie.FixedPoint.reduce q
  have spec := correct (pad w src) (positive_weights w src) (boundary_search_refuses w _ _ _)
  exact ((spec.trans (pad_exact w src)).trans (DoubleCover.Tie.FixedPoint.reduce_correct q)).symm

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.FixedPadding
