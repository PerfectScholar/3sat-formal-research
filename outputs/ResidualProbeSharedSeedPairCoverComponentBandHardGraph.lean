import ResidualProbeSharedSeedPairCoverComponentBandStructuralStall

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard

open DoubleCover.Tie.FixedPoint (Adjoins within)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Arc Walk)
open ComplementJoin (complement mem_complement)
open TwinQuotient (WeightedQuery weightedWithin readWeight)

def paddingWidth (m : Nat) : Nat := 2*m-1

def bankSize (m : Nat) : Nat := FixedPadding.size (paddingWidth m)

def keep (m : Nat) (e : Nat × Nat) : Bool :=
  if e.1 < 2*m ∧ bankSize m ≤ e.2 ∧ e.2 < 2*bankSize m
  then decide (e.1 < m ↔ e.2 < bankSize m+m)
  else true

def cross (m : Nat) : Edges :=
  (List.range m).flatMap (fun a => (List.range' m m).map (a, ·))

def graph (m : Nat) (g : Edges) : Edges :=
  (FixedPadding.graph (paddingWidth m) g).filter (keep m) ++ cross m

theorem hub_count {m : Nat} (positive : 0 < m) :
    FixedPadding.hubCount (paddingWidth m) = 2*m := by
  unfold FixedPadding.hubCount paddingWidth
  omega

theorem hub_le_bank {m : Nat} (positive : 0 < m) : 2*m ≤ bankSize m := by
  rw [← hub_count positive]
  exact FixedPadding.hub_le_size _

theorem bank_large (m : Nat) : 9 ≤ bankSize m := by
  unfold bankSize
  rw [UnitGuardStall.size_formula]
  omega

theorem mem_cross {m a b : Nat} : (a,b) ∈ cross m ↔ a < m ∧ m ≤ b ∧ b < 2*m := by
  simp only [cross,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_range'_1,Prod.mk.injEq]
  constructor
  · rintro ⟨a',ha,b',⟨lower,upper⟩,rfl,rfl⟩
    exact ⟨ha,lower,by omega⟩
  · rintro ⟨ha,lower,upper⟩
    exact ⟨a,ha,b,⟨lower,by omega⟩,rfl,rfl⟩

theorem mem_graph {m : Nat} {g : Edges} {e : Nat × Nat} :
    e ∈ graph m g ↔ (e ∈ FixedPadding.graph (paddingWidth m) g ∧ keep m e = true) ∨ e ∈ cross m := by
  simp [graph,List.mem_append,List.mem_filter]

theorem shifted_present {m : Nat} {g : Edges} {e : Nat × Nat} (present : e ∈ g)
    (positive : 0 < m) :
    (FixedPadding.lift (paddingWidth m) e.1,FixedPadding.lift (paddingWidth m) e.2) ∈ graph m g := by
  refine mem_graph.mpr (.inl ⟨FixedPadding.shifted_edge present,?_⟩)
  have outside : ¬ FixedPadding.lift (paddingWidth m) e.1 < 2*m := by
    have n := hub_le_bank positive
    unfold FixedPadding.lift
    change ¬ 2*bankSize m+e.1 < 2*m
    omega
  simp [keep,outside]

theorem guard_present {m x : Nat} {g : Edges} (small : x < bankSize m) :
    (x,bankSize m+x) ∈ graph m g := by
  refine mem_graph.mpr (.inl ⟨FixedPadding.guard_edge small,?_⟩)
  unfold keep
  split
  · exact decide_eq_true (by omega)
  · rfl

theorem arm_present {m i : Nat} {g : Edges} {e : Nat × Nat} (positive : 0 < m)
    (small : i < FixedPadding.armCount (paddingWidth m))
    (spoke : e ∈ RookInducedClaw.edges (FixedPadding.center (paddingWidth m) i)) : e ∈ graph m g := by
  refine mem_graph.mpr (.inl ⟨FixedPadding.arm_edge small spoke,?_⟩)
  have low := (FixedPadding.arm_scope small (RookInducedClaw.edge_names spoke).1).1
  rw [hub_count positive] at low
  simp [keep,Nat.not_lt_of_ge low]

theorem active_iff {m x : Nat} {g : Edges} (positive : 0 < m) :
    x ∈ vertices (graph m g) ↔
      x < 2*bankSize m ∨ ∃ v ∈ vertices g, FixedPadding.lift (paddingWidth m) v = x := by
  constructor
  · intro live
    obtain ⟨e,seen,side⟩ := vertices_iff.mp live
    rcases mem_graph.mp seen with ⟨original,_⟩ | added
    · exact FixedPadding.mem_vertices_graph.mp (vertices_iff.mpr ⟨e,original,side⟩)
    · obtain ⟨a,b⟩ := e
      obtain ⟨left,_,right⟩ := mem_cross.mp added
      have bank := hub_le_bank positive
      exact .inl (side.elim (fun h => by dsimp at h; omega) (fun h => by dsimp at h; omega))
  · rintro (reserved | ⟨y,live,rfl⟩)
    · by_cases low : x < bankSize m
      · exact vertices_iff.mpr ⟨_,guard_present low,.inl rfl⟩
      · have mate : x = bankSize m+(x-bankSize m) := by omega
        have guarded := guard_present (g := g) (m := m) (x := x-bankSize m) (by omega)
        exact vertices_iff.mpr ⟨_,guarded,.inr mate⟩
    · obtain ⟨⟨a,b⟩,edge,side⟩ := vertices_iff.mp live
      exact vertices_iff.mpr ⟨_,shifted_present edge positive,
        side.imp (congrArg (FixedPadding.lift (paddingWidth m))) (congrArg (FixedPadding.lift (paddingWidth m)))⟩

theorem hub_join {m h x : Nat} {g : Edges} (positive : 0 < m) (hub : h < 2*m)
    (nonHub : 2*m ≤ x) (active : x ∈ vertices (graph m g))
    (assignment : bankSize m ≤ x → x < 2*bankSize m → (h < m ↔ x < bankSize m+m)) :
    (h,x) ∈ graph m g := by
  have original := FixedPadding.mem_vertices_graph.mpr ((active_iff positive).mp active)
  have originalEdge := FixedPadding.join_edge (by rwa [hub_count positive]) original (by rwa [hub_count positive])
  refine mem_graph.mpr (.inl ⟨originalEdge,?_⟩)
  unfold keep
  split
  · rename_i selected
    exact decide_eq_true (assignment selected.2.1 selected.2.2)
  · rfl

theorem other_edges_original {m : Nat} {g : Edges} {e : Nat × Nat}
    (seen : e ∈ graph m g) (left : 2*m ≤ e.1) :
    e ∈ FixedPadding.graph (paddingWidth m) g := by
  rcases mem_graph.mp seen with old | added
  · exact old.1
  · obtain ⟨a,b⟩ := e
    have low := (mem_cross.mp added).1
    dsimp at left low
    omega

theorem match_shape {m : Nat} {g : Edges} (positive : 0 < m) :
    UnitGuardStall.GuardShape (bankSize m) (graph m g) := by
  refine ⟨fun _ bound => guard_present bound,?_⟩
  intro e edge left right
  have hubs := hub_le_bank positive
  have old := other_edges_original edge (hubs.trans left)
  rcases FixedPadding.mem_graph.mp old with ⟨p,_,rfl⟩ | ⟨i,hi,spoke⟩ | ⟨x,hx,rfl⟩ | ⟨h,hh,x,_,rfl⟩
  · exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  · have conflict := (FixedPadding.arm_scope hi (RookInducedClaw.edge_names spoke).1).2
    exact (Nat.not_lt_of_ge left conflict).elim
  · exact (Nat.not_lt_of_ge left hx).elim
  · rw [hub_count positive] at hh
    exact (Nat.not_lt_of_ge (hubs.trans left) hh).elim

theorem into_high {m x y : Nat} {g : Edges} (positive : 0 < m)
    (low : bankSize m ≤ y) (high : y < 2*bankSize m) (seen : (x,y) ∈ graph m g) :
    (x < 2*m ∧ (x < m ↔ y < bankSize m+m)) ∨
      (x < bankSize m ∧ y = bankSize m+x) := by
  have hubs := hub_le_bank positive
  have old : (x,y) ∈ FixedPadding.graph (paddingWidth m) g ∧ keep m (x,y) = true := by
    rcases mem_graph.mp seen with old | added
    · exact old
    · have hy := (mem_cross.mp added).2.2
      omega
  rcases FixedPadding.mem_graph.mp old.1 with ⟨p,_,same⟩ | ⟨i,hi,spoke⟩ | ⟨z,hz,same⟩ | ⟨h,hh,z,_,same⟩
  · have cannot := congrArg Prod.snd same
    change FixedPadding.lift (paddingWidth m) p.2 = y at cannot
    unfold FixedPadding.lift at cannot
    change 2*bankSize m+p.2 = y at cannot
    omega
  · exact (Nat.not_lt_of_ge low (FixedPadding.arm_scope hi (RookInducedClaw.edge_names spoke).2).2).elim
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    exact .inr ⟨hz,rfl⟩
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    rw [hub_count positive] at hh
    exact .inl ⟨hh,by simpa [keep,hh,low,high] using old.2⟩

theorem no_from_high {m x y : Nat} {g : Edges} (positive : 0 < m)
    (low : bankSize m ≤ x) (high : x < 2*bankSize m) : (x,y) ∉ graph m g := by
  intro edge
  have hubs := hub_le_bank positive
  have old := other_edges_original edge (hubs.trans low)
  rcases FixedPadding.mem_graph.mp old with ⟨p,_,same⟩ | ⟨i,hi,spoke⟩ | ⟨z,hz,same⟩ | ⟨h,hh,z,_,same⟩
  · have cannot := congrArg Prod.fst same
    change FixedPadding.lift (paddingWidth m) p.1 = x at cannot
    unfold FixedPadding.lift at cannot
    change 2*bankSize m+p.1 = x at cannot
    omega
  · exact (Nat.not_lt_of_ge low (FixedPadding.arm_scope hi (RookInducedClaw.edge_names spoke).1).2).elim
  · have hx : z = x := congrArg Prod.fst same
    exact Nat.not_lt_of_ge low (hx ▸ hz)
  · rw [hub_count positive] at hh
    have hx : h = x := congrArg Prod.fst same
    exact Nat.not_lt_of_ge (hubs.trans low) (hx ▸ hh)

def highBank (m : Nat) : List Nat := List.range' (bankSize m) (bankSize m)

theorem reservoir {m cap : Nat} {g : Edges} (big : cap+1 < m) :
    Reservoir cap (graph m g) (highBank m) := by
  have pos : 0 < m := by omega
  have hubs := hub_le_bank pos
  refine ⟨?_,?_⟩
  · intro x hx y hy _ adjacent
    simp only [highBank,List.mem_range'_1] at hx hy
    exact adjacent.elim (no_from_high pos hx.1 (by omega)) (no_from_high pos hy.1 (by omega))
  · intro x live
    let first := x < m ∨ bankSize m ≤ x ∧ x < bankSize m+m
    let start := if first then bankSize m+m else bankSize m
    refine ⟨List.range' start m,List.nodup_range',by simpa,?_⟩
    intro y seen
    have fit := List.mem_range'_1.mp seen
    have opposite : bankSize m ≤ y ∧ y < 2*bankSize m ∧
        (first → bankSize m+m ≤ y) ∧ (¬ first → y < bankSize m+m) := by
      by_cases h : first
      · simp [start,h] at fit
        exact ⟨by omega,by omega,fun _ => fit.1,fun abs => (abs h).elim⟩
      · simp [start,h] at fit
        exact ⟨fit.1,by omega,fun abs => (h abs).elim,fun _ => fit.2⟩
    have different : x ≠ y := by
      intro equal
      subst y
      by_cases h : first
      · rcases h with h | ⟨_,h⟩
        · have := opposite.2.2.1 (.inl h)
          omega
        · have := opposite.2.2.1 (.inr ⟨opposite.1,h⟩)
          omega
      · exact h (.inr ⟨opposite.1,opposite.2.2.2 h⟩)
    have notAdjacent : ¬ Adjoins (graph m g) x y := by
      rintro (forward | backward)
      · rcases into_high pos opposite.1 opposite.2.1 forward with ⟨isHub,pair⟩ | ⟨isLow,eq⟩
        · by_cases h : x < m
          · have := opposite.2.2.1 (.inl h)
            have := pair.mp h
            omega
          · have notFirst : ¬ first := fun h' => h'.elim h (fun a => by omega)
            exact h (pair.mpr (opposite.2.2.2 notFirst))
        · by_cases h : x < m
          · have := opposite.2.2.1 (.inl h)
            omega
          · have notFirst : ¬ first := fun h' => h'.elim h (fun a => by omega)
            have := opposite.2.2.2 notFirst
            omega
      · exact no_from_high pos opposite.1 opposite.2.1 backward
    have inBank : y ∈ highBank m := by
      exact List.mem_range'_1.mpr ⟨opposite.1,by omega⟩
    have yActive : y ∈ vertices (graph m g) := (active_iff pos).mpr (.inl opposite.2.1)
    exact ⟨inBank,mem_complement.mpr ⟨live,yActive,different,notAdjacent⟩⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard
