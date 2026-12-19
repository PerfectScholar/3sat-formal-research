import ResidualProbeSharedSeedPairCoverFactoredFixedGraph
import ResidualProbeSharedSeedPairFixedPointNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.FixedPadding

open Function
open TwinQuotient (WeightedQuery weightedWithin readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)

abbrev Query := Edges × Nat

def weight (w budget x : Nat) : Nat :=
  if size w ≤ x ∧ x < 2*size w then budget+1 else 1

def weighted (w : Nat) (data : Edges × Nat) : WeightedQuery :=
  ((data.1,(vertices data.1).map (fun x => (x,weight w data.2 x))),data.2)

def pad (w : Nat) (q : Query) : WeightedQuery := weighted w (graph w q.1,q.2+size w)

theorem size_pos (w : Nat) : 0 < size w := by
  unfold size center hubCount armCount
  omega

theorem read_tabulated {xs : List Nat} {weightAt : Nat → Nat} {x : Nat} (live : x ∈ xs) :
    readWeight (xs.map (fun v => (v,weightAt v))) x = weightAt x := by
  let table := xs.map (fun v => (v,weightAt v))
  change readWeight table x = _
  unfold readWeight
  cases found : table.find? (fun e => e.1 == x) with
  | none =>
    have member : (x,weightAt x) ∈ table := List.mem_map_of_mem live
    have off := List.find?_eq_none.mp found _ member
    simp at off
  | some e =>
    have same : e.1 = x := beq_iff_eq.mp (List.find?_some (p := fun e : Nat × Nat => e.1 == x) found)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    exact congrArg weightAt same

theorem active_weight {w x : Nat} {data : Edges × Nat} (live : x ∈ vertices data.1) :
    readWeight (weighted w data).1.2 x = weight w data.2 x :=
  read_tabulated live

theorem pad_weight {w x : Nat} {q : Query} (live : x ∈ vertices (pad w q).1.1) :
    readWeight (pad w q).1.2 x = weight w (q.2+size w) x :=
  active_weight (w := w) (data := (graph w q.1,q.2+size w)) live

theorem positive_weights (w : Nat) (q : Query) :
    ∀ x ∈ vertices (pad w q).1.1, 0 < readWeight (pad w q).1.2 x := by
  intro x hx
  rw [pad_weight hx]
  unfold weight
  split <;> omega

theorem heavy_exact {w x : Nat} {q : Query} (live : x ∈ vertices (pad w q).1.1) :
    (pad w q).2 < readWeight (pad w q).1.2 x ↔ size w ≤ x ∧ x < 2*size w := by
  rw [pad_weight live]
  change q.2+size w < weight w (q.2+size w) x ↔ _
  have pos := size_pos w
  unfold weight
  split <;> omega

private theorem unit_weight {w x : Nat} {q : Query} (live : x ∈ vertices (graph w q.1))
    (light : x < size w ∨ 2*size w ≤ x) : readWeight (pad w q).1.2 x = 1 := by
  rw [pad_weight (w := w) (q := q) live]
  have outside : ¬ (size w ≤ x ∧ x < 2*size w) := by omega
  simp [weight,outside]

private theorem heavy_unselected {q : WeightedQuery} {s : Finset Nat} {x : Nat}
    (budget : (∑ a ∈ s, readWeight q.1.2 a) ≤ q.2) (heavy : q.2 < readWeight q.1.2 x) :
    x ∉ s := by
  intro selected
  have low : readWeight q.1.2 x ≤ ∑ a ∈ s, readWeight q.1.2 a := by
    simpa only [Finset.sum_singleton] using (Finset.sum_le_sum_of_subset
      (f := readWeight q.1.2) (Finset.singleton_subset_iff.mpr selected))
  exact (Nat.not_lt_of_ge (low.trans budget)) heavy

private theorem image_card {w : Nat} {s : Finset Nat} :
    (s.image (lift w)).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ same => Nat.add_left_cancel same)

private theorem charge_cover {w : Nat} {q : Query} {table : Edges} {s : Finset Nat}
    (inside : s ⊆ (vertices q.1).toFinset)
    (units : ∀ x ∈ vertices (graph w q.1), x < size w ∨ 2*size w ≤ x → readWeight table x = 1) :
    let full := Finset.range (size w) ∪ s.image (lift w)
    (∑ a ∈ full, readWeight table a) = size w + s.card := by
  let full := Finset.range (size w) ∪ s.image (lift w)
  have disjoint : Disjoint (Finset.range (size w)) (s.image (lift w)) := by
    apply Finset.disjoint_left.mpr
    intro x cheap raised
    have bound := Finset.mem_range.mp cheap
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp raised
    unfold lift at bound
    omega
  have unit (a : Nat) (ha : a ∈ full) : readWeight table a = 1 := by
    rcases Finset.mem_union.mp ha with cheap | old
    · have cost := Finset.mem_range.mp cheap
      exact units a (mem_vertices_graph.mpr (.inl (by omega))) (.inl cost)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp old
      exact units _ (mem_vertices_graph.mpr (.inr ⟨x,List.mem_toFinset.mp (inside hx),rfl⟩))
        (.inr (Nat.le_add_right ..))
  change (∑ a ∈ full, readWeight table a) = _
  rw [Finset.sum_congr rfl unit]
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one]
  exact (Finset.card_union_of_disjoint disjoint).trans (by rw [Finset.card_range,image_card])

theorem guard_cover_exact (w : Nat) (q : Query) (table : Edges)
    (units : ∀ x ∈ vertices (graph w q.1), x < size w ∨ 2*size w ≤ x → readWeight table x = 1)
    (excluded : ∀ s : Finset Nat, edgeCover (graph w q.1) s → CoverPlateau.score table s ≤ q.2+size w →
      ∀ x, size w ≤ x ∧ x < 2*size w → x ∉ s) :
    weightedWithin ((graph w q.1,table),q.2+size w) ↔ DoubleCover.Tie.FixedPoint.within q := by
  constructor
  · rintro ⟨t,cover,budget⟩
    let source := (vertices q.1).toFinset.filter (fun v => lift w v ∈ t)
    have stays : source ⊆ (vertices q.1).toFinset := Finset.filter_subset ..
    have cheap : Finset.range (size w) ⊆ t := by
      intro x hx
      have pay := Finset.mem_range.mp hx
      have mate : size w ≤ size w+x ∧ size w+x < 2*size w := by omega
      exact (cover (x,size w+x) (guard_edge pay)).resolve_right
        (excluded t cover budget _ mate)
    have raised : source.image (lift w) ⊆ t := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hv).2
    have charge := charge_cover (w := w) (q := q) stays units
    have bounded := (Finset.sum_le_sum_of_subset (Finset.union_subset cheap raised)).trans budget
    rw [charge] at bounded
    change size w+source.card ≤ q.2+size w at bounded
    refine ⟨source,?_,by omega⟩
    intro e he
    exact (cover (lift w e.1,lift w e.2) (shifted_edge he)).imp
      (fun h => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩),h⟩)
      (fun h => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩),h⟩)
  · rintro ⟨s,cover,limit⟩
    let chosen := s ∩ (vertices q.1).toFinset
    let full := Finset.range (size w) ∪ chosen.image (lift w)
    have bounded : chosen.card ≤ q.2 := (Finset.card_le_card Finset.inter_subset_left).trans limit
    have charge := charge_cover (w := w) (q := q) (s := chosen) Finset.inter_subset_right units
    refine ⟨full,?_,?_⟩
    · intro e he
      have cheap {x : Nat} (small : x < size w) : x ∈ full := Finset.mem_union_left _ (Finset.mem_range.mpr small)
      rcases mem_graph.mp he with ⟨p,hp,rfl⟩ | ⟨i,hi,arm⟩ | ⟨x,hx,rfl⟩ | ⟨h,hh,x,_,rfl⟩
      · have selected {x : Nat} (hx : x ∈ s) (seen : x ∈ vertices q.1) : lift w x ∈ full :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,
            Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr seen⟩,rfl⟩)
        exact (cover p hp).imp
          (fun hx => selected hx (vertices_iff.mpr ⟨p,hp,.inl rfl⟩))
          (fun hx => selected hx (vertices_iff.mpr ⟨p,hp,.inr rfl⟩))
      · exact .inl (cheap (arm_scope hi (RookInducedClaw.edge_names arm).1).2)
      · exact .inl (cheap hx)
      · exact .inl (cheap (hh.trans_le (hub_le_size w)))
    · rw [charge]
      change size w+chosen.card ≤ q.2+size w
      omega

theorem pad_exact (w : Nat) (q : Query) : weightedWithin (pad w q) ↔ DoubleCover.Tie.FixedPoint.within q := by
  apply guard_cover_exact w q (pad w q).1.2
  · exact fun _ live light => unit_weight live light
  · intro s _ budget x hm
    have live : x ∈ vertices (pad w q).1.1 := mem_vertices_graph.mpr (.inl hm.2)
    exact heavy_unselected (q := pad w q) budget ((heavy_exact live).mpr hm)

def heavyVertices (q : WeightedQuery) : List Nat :=
  (vertices q.1.1).filter (fun x => decide (q.2 < readWeight q.1.2 x))

def neighborsOf (g : Edges) (excluded : List Nat) : List Nat :=
  (vertices g).filter (fun x => excluded.any (adjacent g x))

def forcedVertices (q : WeightedQuery) : List Nat := neighborsOf q.1.1 (heavyVertices q)

theorem mate_neighbors {w x y : Nat} {g : Edges}
    (mate : size w ≤ y ∧ y < 2*size w) (linked : Adjoins (graph w g) x y) : x < size w := by
  have hubs := hub_le_size w
  rcases linked with h | h
  · rcases mem_graph.mp h with ⟨e,_,eq⟩ | ⟨i,hi,arm⟩ | ⟨v,hv,eq⟩ | ⟨hub,hh,_,_,eq⟩
    · have same := congrArg Prod.snd eq
      dsimp [lift] at same
      omega
    · have bound := arm_scope hi (RookInducedClaw.edge_names arm).2
      omega
    · have same := congrArg Prod.fst eq
      dsimp at same
      omega
    · have same := congrArg Prod.fst eq
      dsimp at same
      omega
  · rcases mem_graph.mp h with ⟨e,_,eq⟩ | ⟨i,hi,arm⟩ | ⟨v,hv,eq⟩ | ⟨hub,hh,_,_,eq⟩
    · have same := congrArg Prod.fst eq
      dsimp [lift] at same
      omega
    · have bound := arm_scope hi (RookInducedClaw.edge_names arm).1
      omega
    · have same := congrArg Prod.fst eq
      dsimp at same
      omega
    · have same := congrArg Prod.fst eq
      dsimp at same
      omega

theorem forced_members (w : Nat) (q : Query) (x : Nat) :
    x ∈ forcedVertices (pad w q) ↔ x < size w := by
  simp only [forcedVertices,neighborsOf,heavyVertices,List.mem_filter,List.any_eq_true,decide_eq_true_eq,
    WeightedTwins.adjacent_iff]
  constructor
  · rintro ⟨_,y,⟨hy,heavy⟩,linked⟩
    exact mate_neighbors ((heavy_exact hy).mp heavy) linked
  · intro cheap
    have edge := guard_edge (g := q.1) cheap
    have here : x ∈ vertices (pad w q).1.1 := vertices_iff.mpr ⟨_,edge,.inl rfl⟩
    have there : size w+x ∈ vertices (pad w q).1.1 := vertices_iff.mpr ⟨_,edge,.inr rfl⟩
    exact ⟨here,size w+x,⟨there,(heavy_exact there).mpr (by omega)⟩,.inl edge⟩

def commitPeel (q : WeightedQuery) (forced : List Nat) : WeightedQuery :=
  let tax := CoverPlateau.listScore q.1.2 forced
  if tax ≤ q.2 then ((Pivot.drop q.1.1 forced,q.1.2),q.2-tax) else WeightedTwins.rejected

def peel (q : WeightedQuery) : WeightedQuery := commitPeel q (forcedVertices q)

theorem commitPeel_exact {q : WeightedQuery} {forced : List Nat} (unique : forced.Nodup)
    (must : ∀ s : Finset Nat, edgeCover q.1.1 s → CoverPlateau.score q.1.2 s ≤ q.2 → forced.toFinset ⊆ s) :
    weightedWithin (commitPeel q forced) ↔ weightedWithin q := by
  have mustPay : weightedWithin q ↔ ∃ s : Finset Nat,
      edgeCover q.1.1 s ∧ CoverPlateau.score q.1.2 s ≤ q.2 ∧ forced.toFinset ⊆ s := by
    constructor
    · rintro ⟨s,hit,budget⟩
      exact ⟨s,hit,budget,must s hit budget⟩
    · rintro ⟨s,hit,budget,_⟩
      exact ⟨s,hit,budget⟩
  rw [mustPay,RookCliqueCut.paid_split unique]
  unfold commitPeel
  change weightedWithin (if CoverPlateau.listScore q.1.2 forced ≤ q.2 then _
    else WeightedTwins.rejected) ↔ _
  split
  next paid => simp [paid]
  next unpaid => simp [unpaid,WeightedTwins.rejected_false]

theorem peel_exact (q : WeightedQuery) : weightedWithin (peel q) ↔ weightedWithin q := by
  apply commitPeel_exact ((List.nodup_dedup _).filter _)
  intro s hit budget x hx
  have picked := List.mem_toFinset.mp hx
  change x ∈ neighborsOf q.1.1 (heavyVertices q) at picked
  simp only [neighborsOf,heavyVertices,List.mem_filter,List.any_eq_true,
    decide_eq_true_eq,WeightedTwins.adjacent_iff] at picked
  obtain ⟨_,y,⟨_,heavy⟩,link⟩ := picked
  have out := heavy_unselected budget heavy
  exact link.elim (fun edge => (hit (x,y) edge).resolve_right out)
    (fun edge => (hit (y,x) edge).resolve_left out)

theorem cost_of_cheap {w : Nat} {table : Edges} {forced : List Nat} (unique : forced.Nodup)
    (keys : ∀ x, x ∈ forced ↔ x < size w)
    (unit : ∀ x < size w, readWeight table x = 1) :
    CoverPlateau.listScore table forced = size w := by
  have names : forced.toFinset = Finset.range (size w) := by
    ext x
    simp only [List.mem_toFinset,keys,Finset.mem_range]
  rw [CoverPlateau.listScore_eq _ unique,names]
  have one (x : Nat) (hx : x ∈ Finset.range (size w)) : readWeight table x = 1 :=
    unit x (Finset.mem_range.mp hx)
  unfold CoverPlateau.score
  rw [Finset.sum_congr rfl one]
  simp

theorem drop_cheap {w : Nat} {g : Edges} {forced : List Nat}
    (keys : ∀ x, x ∈ forced ↔ x < size w) : Pivot.drop (graph w g) forced = shifted w g := by
  let keep := fun e : Nat × Nat => !(forced.contains e.1 || forced.contains e.2)
  have safe : (shifted w g).filter keep = shifted w g := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    have name (x : Nat) : lift w x ∉ forced :=
      fun bad => by have small := (keys _).mp bad; unfold lift at small; omega
    simp [keep,name]
  have none {g : Edges} (all : ∀ e ∈ g, e.1 < size w) : g.filter keep = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨member,kept⟩ := List.mem_filter.mp he
    have forcedHere := (keys _).mpr (all e member)
    simp [keep] at kept
    exact kept.1 forcedHere
  have armNil : (arms w).filter keep = [] := by
    apply none
    intro e he
    obtain ⟨i,hi,piece⟩ := List.mem_flatMap.mp he
    exact (arm_scope (List.mem_range.mp hi) (RookInducedClaw.edge_names piece).1).2
  have guardNil : (guards w).filter keep = [] := by
    apply none
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact List.mem_range.mp hx
  have joinsNil : (joins w g).filter keep = [] := by
    apply none
    intro e he
    obtain ⟨h,hh,edge⟩ := List.mem_flatMap.mp he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp edge
    exact (List.mem_range.mp hh).trans_le (hub_le_size w)
  change (graph w g).filter keep = _
  simp only [graph,List.filter_append,safe,armNil,guardNil,joinsNil,List.append_nil]

theorem forced_cost (w : Nat) (q : Query) :
    CoverPlateau.listScore (pad w q).1.2 (forcedVertices (pad w q)) = size w :=
  cost_of_cheap ((List.nodup_dedup _).filter _) (forced_members w q) (fun _ hx =>
    unit_weight (mem_vertices_graph.mpr (.inl (by omega))) (.inl hx))

theorem forced_drop (w : Nat) (q : Query) :
    Pivot.drop (pad w q).1.1 (forcedVertices (pad w q)) = shifted w q.1 :=
  drop_cheap (forced_members w q)

theorem peel_recovers (w : Nat) (q : Query) :
    peel (pad w q) = ((shifted w q.1,(pad w q).1.2),q.2) := by
  unfold peel commitPeel
  dsimp only
  rw [forced_cost]
  have affordable : size w ≤ (pad w q).2 := Nat.le_add_left ..
  rw [ite_eq_left affordable,forced_drop]
  change ((shifted w q.1,(pad w q).1.2),q.2+size w-size w) = _
  rw [Nat.add_sub_cancel]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.FixedPadding
