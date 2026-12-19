import ResidualProbeSharedSeedPairCoverFactoredFixedPadding

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.Threshold

open Function
open TwinQuotient (WeightedQuery weightedWithin readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)
open FixedPadding (forcedVertices commitPeel peel)

def step (width : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  if q = WeightedTwins.rejected then none else
    let forced := forcedVertices q
    if forced.isEmpty then (Partial.discover width q).map tidy else some (commitPeel q forced)

def tick (width : Nat) : WeightedQuery → WeightedQuery := Schedule.tick (step width)
def scan (width : Nat) : Scan → Scan := Schedule.scan (step width)

def close (width : Nat) (q : WeightedQuery) : WeightedQuery :=
  ((scan width)^[fuel q] (false,q)).2

theorem step_forced {q : WeightedQuery} {width : Nat}
    (live : q ≠ WeightedTwins.rejected) (found : forcedVertices q ≠ []) :
    step width q = some (peel q) := by
  have notEmpty : (forcedVertices q).isEmpty = false :=
    Bool.eq_false_iff.mpr fun empty => found (List.isEmpty_iff.mp empty)
  simp [step,live,notEmpty,peel]

theorem step_boundary {q : WeightedQuery} {width : Nat} (empty : forcedVertices q = []) :
    step width q = Closure.step width q := by
  by_cases terminal : q = WeightedTwins.rejected <;> simp [step,Closure.step,terminal,empty]

theorem step_source {q next : WeightedQuery} {width : Nat} (h : step width q = some next) :
    (q ≠ WeightedTwins.rejected ∧ forcedVertices q ≠ [] ∧ next = peel q) ∨
      Closure.step width q = some next := by
  by_cases empty : forcedVertices q = []
  · exact .inr (by simpa only [step_boundary empty] using h)
  · have live : q ≠ WeightedTwins.rejected := by
      intro done
      simp [step,done] at h
    rw [step_forced live empty] at h
    exact .inl ⟨live,empty,(Option.some.inj h).symm⟩

theorem step_exact {q next : WeightedQuery} {width : Nat} (h : step width q = some next) :
    weightedWithin next ↔ weightedWithin q := by
  rcases step_source h with ⟨_,_,rfl⟩ | old
  · exact FixedPadding.peel_exact q
  · exact Closure.step_exact old

theorem peel_progress {q : WeightedQuery} (found : forcedVertices q ≠ []) :
    peel q = WeightedTwins.rejected ∨ (vertices (peel q).1.1).length < (vertices q.1.1).length := by
  unfold peel commitPeel
  dsimp only
  by_cases paid : CoverPlateau.listScore q.1.2 (forcedVertices q) ≤ q.2
  · simp only [ite_eq_left paid]
    apply Or.inr
    let kept := (vertices (Pivot.drop q.1.1 (forcedVertices q))).toFinset
    let original := (vertices q.1.1).toFinset
    have sub : kept ⊆ original := fun _ hx => List.mem_toFinset.mpr
      (Pivot.vertices_mono (fun _ he => (Pivot.drop_iff.mp he).1) (List.mem_toFinset.mp hx))
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ found
    have active : x ∈ original := List.mem_toFinset.mpr (List.mem_filter.mp hx).1
    have absent : x ∉ kept := by
      intro selected
      obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp selected)
      obtain ⟨_,noLeft,noRight⟩ := Pivot.drop_iff.mp he
      exact side.elim (fun eq => noLeft (eq ▸ hx)) (fun eq => noRight (eq ▸ hx))
    have proper : kept ⊂ original := Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun same => absent (same.symm ▸ active)⟩
    have small := Finset.card_lt_card proper
    have after : kept.card = (vertices (Pivot.drop q.1.1 (forcedVertices q))).length :=
      List.toFinset_card_of_nodup (List.nodup_dedup _)
    have before : original.card = (vertices q.1.1).length :=
      List.toFinset_card_of_nodup (List.nodup_dedup _)
    rw [after,before] at small
    exact small
  · simp [paid]

theorem step_decreases {q next : WeightedQuery} {width : Nat} (h : step width q = some next) :
    rank next < rank q := by
  rcases step_source h with ⟨live,found,rfl⟩ | old
  · unfold rank
    rw [ite_eq_right live]
    rcases peel_progress found with done | smaller
    · simp [done]
    · split <;> omega
  · exact Closure.step_decreases old

theorem close_eq (width : Nat) (q : WeightedQuery) : close width q = (tick width)^[fuel q] q :=
  Schedule.scan_iterates (step width) q (fuel q)

theorem close_exact (width : Nat) (q : WeightedQuery) :
    weightedWithin (close width q) ↔ weightedWithin q := by
  rw [close_eq]
  exact Schedule.iterate_exact step_exact q (fuel q)

theorem close_stops (width : Nat) (q : WeightedQuery) : step width (close width q) = none := by
  rw [close_eq]
  exact Schedule.iterate_stops step_decreases q (fuel q) (by unfold rank fuel; split <;> omega)

theorem no_forced_iff_affordable (q : WeightedQuery) :
    forcedVertices q = [] ↔ ∀ x ∈ vertices q.1.1, readWeight q.1.2 x ≤ q.2 := by
  constructor
  · intro empty x hx
    apply Nat.le_of_not_gt
    intro heavy
    have noNeighbor {y : Nat} (hy : y ∈ vertices q.1.1) (adj : Adjoins q.1.1 y x) : False := by
      have present : y ∈ forcedVertices q := by
        simp only [forcedVertices,FixedPadding.neighborsOf,FixedPadding.heavyVertices,List.mem_filter,List.any_eq_true,
          decide_eq_true_eq,WeightedTwins.adjacent_iff]
        exact ⟨hy,x,⟨hx,heavy⟩,adj⟩
      rw [empty] at present
      exact List.not_mem_nil present
    obtain ⟨e,he,side⟩ := vertices_iff.mp hx
    rcases side with rfl | rfl
    · exact noNeighbor (vertices_iff.mpr ⟨e,he,.inr rfl⟩) (.inr he)
    · exact noNeighbor (vertices_iff.mpr ⟨e,he,.inl rfl⟩) (.inl he)
  · intro affordable
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    simp only [forcedVertices,FixedPadding.neighborsOf,FixedPadding.heavyVertices,List.mem_filter,List.any_eq_true,
      decide_eq_true_eq] at hy
    obtain ⟨_,x,⟨hx,heavy⟩,_⟩ := hy
    exact (Nat.not_lt_of_ge (affordable x hx)) heavy

theorem no_move_iff (width : Nat) (q : WeightedQuery) :
    step width q = none ↔ q = WeightedTwins.rejected ∨ forcedVertices q = [] ∧ Partial.discover width q = none := by
  by_cases terminal : q = WeightedTwins.rejected
  · simp [step,terminal]
  · constructor
    · intro stopped
      have empty : forcedVertices q = [] := by
        by_contra found
        rw [step_forced terminal found] at stopped
        contradiction
      right
      refine ⟨empty,?_⟩
      rw [step_boundary empty] at stopped
      simpa [Closure.step,terminal] using stopped
    · rintro (done | ⟨empty,boundary⟩)
      · exact (terminal done).elim
      · simp [step,terminal,empty,boundary]

theorem close_exhausted (width : Nat) (q : WeightedQuery) :
    close width q = WeightedTwins.rejected ∨
      forcedVertices (close width q) = [] ∧ Partial.discover width (close width q) = none :=
  (no_move_iff _ _).mp (close_stops width q)

theorem close_affordable (width : Nat) (q : WeightedQuery) :
    let out := close width q
    out = WeightedTwins.rejected ∨
      (∀ x ∈ vertices out.1.1, readWeight out.1.2 x ≤ out.2) ∧ Partial.discover width out = none :=
  (close_exhausted width q).imp_right (fun h => ⟨(no_forced_iff_affordable _).mp h.1,h.2⟩)

theorem close_idempotent (width : Nat) (q : WeightedQuery) :
    close width (close width q) = close width q := by
  rw [close_eq]
  exact iterate_fixed (by simp [tick,Schedule.tick,close_stops]) _

theorem close_eq_at_stop {width : Nat} {q : WeightedQuery} {i : Nat} (within : i ≤ fuel q)
    (stopped : step width ((tick width)^[i] q) = none) : close width q = (tick width)^[i] q := by
  have fixed : tick width ((tick width)^[i] q) = (tick width)^[i] q := by
    change (step width ((tick width)^[i] q)).getD _ = _
    simp only [stopped,Option.getD_none]
  rw [close_eq,show fuel q = (fuel q-i)+i by omega,iterate_add_apply]
  exact iterate_fixed fixed _

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.Threshold
