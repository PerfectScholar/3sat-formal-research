import ResidualProbeSharedSeedPairCoverAvoidingEdgeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingEdge.ExactBudget

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin readWeight encWeightedQuery)
open DoubleCover.Tie.FixedPoint (Adjoins)

def weight (w budget x : Nat) : Nat :=
  if FixedPadding.size w ≤ x ∧ x < 2*FixedPadding.size w then budget else 1

def weighted (w : Nat) (data : Edges × Nat) : WeightedQuery :=
  ((data.1,(vertices data.1).map (fun x => (x,weight w data.2 x))),data.2)

def pad (w : Nat) (q : FixedPadding.Query) : WeightedQuery := weighted w (FixedPadding.graph w q.1,q.2+FixedPadding.size w)

theorem pad_read {w x : Nat} {q : FixedPadding.Query} (live : x ∈ vertices (pad w q).1.1) :
    readWeight (pad w q).1.2 x = weight w (q.2+FixedPadding.size w) x :=
  FixedPadding.read_tabulated live

private theorem enough (w : Nat) : 2 ≤ FixedPadding.size w := by
  unfold FixedPadding.size FixedPadding.center FixedPadding.hubCount FixedPadding.armCount
  omega

theorem positive_affordable (w : Nat) (q : FixedPadding.Query) :
    ∀ x ∈ vertices (pad w q).1.1, 0 < readWeight (pad w q).1.2 x ∧ readWeight (pad w q).1.2 x ≤ (pad w q).2 := by
  intro x hx
  rw [pad_read hx]
  change 0 < weight w (q.2+FixedPadding.size w) x ∧ weight w (q.2+FixedPadding.size w) x ≤ q.2+FixedPadding.size w
  have room := enough w
  unfold weight
  split <;> omega

private theorem unit {w x : Nat} {q : FixedPadding.Query} (live : x ∈ vertices (FixedPadding.graph w q.1))
    (light : x < FixedPadding.size w ∨ 2*FixedPadding.size w ≤ x) : readWeight (pad w q).1.2 x = 1 := by
  rw [pad_read (w := w) (q := q) live]
  have out : ¬ (FixedPadding.size w ≤ x ∧ x < 2*FixedPadding.size w) := by omega
  simp [weight,out]

private theorem edge_is_unit {w : Nat} {q : FixedPadding.Query} {e : Nat × Nat} (he : e ∈ FixedPadding.graph w q.1) :
    edgePrice (pad w q).1.2 e ≤ 1 := by
  have left : e.1 ∈ vertices (FixedPadding.graph w q.1) := vertices_iff.mpr ⟨e,he,.inl rfl⟩
  have cheap : e.1 < FixedPadding.size w ∨ 2*FixedPadding.size w ≤ e.1 := by
    rcases FixedPadding.mem_graph.mp he with ⟨x,_,rfl⟩ | ⟨i,hi,arm⟩ | ⟨x,hx,rfl⟩ | ⟨h,hh,x,_,rfl⟩
    · exact .inr (Nat.le_add_right ..)
    · exact .inl (FixedPadding.arm_scope hi (RookInducedClaw.edge_names arm).1).2
    · exact .inl hx
    · exact .inl (hh.trans_le (FixedPadding.hub_le_size w))
  exact (min_le_left ..).trans_eq (unit left cheap)

theorem excluded_exact (w : Nat) (q : FixedPadding.Query) (x : Nat) :
    x ∈ excluded (pad w q) ↔ FixedPadding.size w ≤ x ∧ x < 2*FixedPadding.size w := by
  rw [excluded_iff]
  constructor
  · rintro ⟨live,over | ⟨e,he,_,_,large⟩⟩
    · exact ((Nat.not_lt_of_ge (positive_affordable w q x live).2) over).elim
    · by_contra notMate
      have room := enough w
      have cheap : x < FixedPadding.size w ∨ 2*FixedPadding.size w ≤ x := by omega
      have paid := unit live cheap
      have edge := edge_is_unit (w := w) (q := q) he
      change q.2+FixedPadding.size w < readWeight (pad w q).1.2 x + edgePrice (pad w q).1.2 e at large
      omega
  · intro mate
    let i := if x = FixedPadding.size w then 1 else 0
    have room := enough w
    have valid : i < FixedPadding.size w := by dsimp [i]; split <;> omega
    have distinct : x ≠ FixedPadding.size w+i := by
      by_cases first : x = FixedPadding.size w <;> simp [i,first]
    have smaller : x ≠ i := by omega
    have here : x ∈ vertices (pad w q).1.1 := FixedPadding.mem_vertices_graph.mpr (.inl mate.2)
    have guard := FixedPadding.guard_edge (g := q.1) valid
    have left : i ∈ vertices (pad w q).1.1 := vertices_iff.mpr ⟨_,guard,.inl rfl⟩
    have right : FixedPadding.size w+i ∈ vertices (pad w q).1.1 := vertices_iff.mpr ⟨_,guard,.inr rfl⟩
    have edge : 0 < edgePrice (pad w q).1.2 (i,FixedPadding.size w+i) := lt_min
      (positive_affordable w q _ left).1 (positive_affordable w q _ right).1
    have full : readWeight (pad w q).1.2 x = (pad w q).2 := by
      rw [pad_read here]
      exact ite_eq_left mate
    exact ⟨here,.inr ⟨_,guard,smaller,distinct,by omega⟩⟩

theorem pad_exact (w : Nat) (q : FixedPadding.Query) : weightedWithin (pad w q) ↔ DoubleCover.Tie.FixedPoint.within q := by
  apply FixedPadding.guard_cover_exact w q (pad w q).1.2
  · exact fun _ live cheap => unit live cheap
  · intro s hit budget x mate
    exact excluded_unselected (q := pad w q) hit budget ((excluded_exact w q x).mpr mate)

theorem forced_members (w : Nat) (q : FixedPadding.Query) (x : Nat) :
    x ∈ forced (pad w q) ↔ x < FixedPadding.size w := by
  simp only [forced,FixedPadding.neighborsOf,List.mem_filter,List.any_eq_true,WeightedTwins.adjacent_iff]
  constructor
  · rintro ⟨_,y,hy,linked⟩
    exact FixedPadding.mate_neighbors ((excluded_exact w q y).mp hy) linked
  · intro cheap
    have edge := FixedPadding.guard_edge (g := q.1) cheap
    have here : x ∈ vertices (pad w q).1.1 := vertices_iff.mpr ⟨_,edge,.inl rfl⟩
    exact ⟨here,FixedPadding.size w+x,(excluded_exact w q _).mpr (by omega),.inl edge⟩

theorem peel_recovers (w : Nat) (q : FixedPadding.Query) :
    peel (pad w q) = ((FixedPadding.shifted w q.1,(pad w q).1.2),q.2) := by
  let f := forced (pad w q)
  have bill := FixedPadding.cost_of_cheap (w := w) (table := (pad w q).1.2) (forced := f)
    ((List.nodup_dedup _).filter _) (forced_members w q)
    (fun x hx => unit (FixedPadding.mem_vertices_graph.mpr (.inl (by omega))) (.inl hx))
  have drop := FixedPadding.drop_cheap (w := w) (g := q.1) (forced_members w q)
  have paid : FixedPadding.size w ≤ (pad w q).2 := Nat.le_add_left ..
  unfold peel FixedPadding.commitPeel
  dsimp only
  rw [show CoverPlateau.listScore (pad w q).1.2 (forced (pad w q)) = FixedPadding.size w from bill,
    ite_eq_left paid,show Pivot.drop (pad w q).1.1 (forced (pad w q)) = FixedPadding.shifted w q.1 from drop]
  change ((FixedPadding.shifted w q.1,(pad w q).1.2),q.2+FixedPadding.size w-FixedPadding.size w) = _
  rw [Nat.add_sub_cancel]

theorem joint_stops (w : Nat) (q : FixedPadding.Query) : Threshold.step w (pad w q) = none := by
  have clear := (Threshold.no_forced_iff_affordable (pad w q)).mpr (fun x hx => (positive_affordable w q x hx).2)
  exact (Threshold.no_move_iff _ _).mpr (.inr ⟨clear,FixedPadding.boundary_search_refuses _ _ _ _⟩)

theorem joint_declines (w : Nat) (q : FixedPadding.Query) : Threshold.portfolio w (pad w q) = none := by
  have next := joint_stops w q
  have fixed : Threshold.close w (pad w q) = pad w q :=
    Threshold.close_eq_at_stop (width := w) (q := pad w q) (i := 0) (Nat.zero_le _) next
  have unchanged : Closure.close w (pad w q) = pad w q :=
    FixedPadding.closes_unchanged w q.1 (pad w q).1.2 (pad w q).2
  have marker : (0,FixedPadding.size w) ∈ (pad w q).1.1 := FixedPadding.guard_edge (by have := enough w; omega)
  have alive : (pad w q).1.1 ≠ [] := fun h => List.not_mem_nil (h ▸ marker)
  have regular : pad w q ≠ WeightedTwins.rejected := by
    intro h
    have also : (0,FixedPadding.size w) ∈ WeightedTwins.rejected.1.1 := h ▸ marker
    have same := congrArg Prod.snd (List.mem_singleton.mp also)
    dsimp at same
    have room := enough w
    omega
  simp [Threshold.portfolio,Threshold.solve,Closure.solve,fixed,unchanged,finish,regular,alive]

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev I := encPair Es N
private abbrev W := encWeightedQuery

private theorem weight_poly (w : Nat) :
    ComputableInPolyTime (fun p : (Edges × Nat) × Nat => weight w p.1.2 p.2) (encPair I N) N := by
  let budget := (fst I N).snd'
  let x := snd I N
  let mate := bool_and' (binary_le' (const (FixedPadding.size w)) x) (binary_lt' x (const (2*FixedPadding.size w)))
  exact (mate.ite budget (const 1)).of_enc_eq (fun p => by
    by_cases a : FixedPadding.size w ≤ p.2 <;> by_cases b : p.2 < 2*FixedPadding.size w <;> simp [weight,a,b])

private theorem weighted_poly (w : Nat) : ComputableInPolyTime (weighted w) I W := by
  let g := fst Es N
  let y := snd I N
  let table := mapWithInput (f := fun (p : Edges × Nat) x => (x,weight w p.2 x))
    (vertices_poly.comp g) (y.prod (weight_poly w))
  exact (g.prod table).prod (snd Es N)

theorem pad_poly (w : Nat) : ComputableInPolyTime (pad w) I W :=
  (weighted_poly w).comp (((FixedPadding.graph_poly w).comp (fst Es N)).prod
    (binary_add' (snd Es N) (const (FixedPadding.size w))))

def FixedCover (w : Nat) : Set WeightedQuery := {q | Threshold.step w q = none ∧
  (∀ x ∈ vertices q.1.1, 0 < readWeight q.1.2 x ∧ readWeight q.1.2 x ≤ q.2) ∧ weightedWithin q}

theorem fixed_cover_npHard (w : Nat) : NPHard W (FixedCover w) := by
  apply VertexCover_npComplete.2.trans
  refine ⟨pad w ∘ DoubleCover.Tie.FixedPoint.reduce,
    (pad_poly w).comp DoubleCover.Tie.FixedPoint.reduce_poly,fun q => ?_⟩
  let src := DoubleCover.Tie.FixedPoint.reduce q
  have exactAnswer := (pad_exact w src).trans (DoubleCover.Tie.FixedPoint.reduce_correct q)
  change q ∈ VertexCover ↔ pad w src ∈ FixedCover w
  exact exactAnswer.symm.trans ⟨fun yes => ⟨joint_stops w src,positive_affordable w src,yes⟩,
    fun shaped => shaped.2.2⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingEdge.ExactBudget
