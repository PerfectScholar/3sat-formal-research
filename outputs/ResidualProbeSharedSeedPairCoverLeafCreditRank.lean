import ResidualProbeSharedSeedPairCoverLeafCredit
import ResidualProbeSharedSeedPairCoverRookDemandSharedLower

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.LeafCredit

open TwinQuotient (WeightedQuery)

/-! A descending-rank parent witness guarantees exhaustion by the raw leaf scan. -/
structure Ranked (g : Edges) (rank : Nat → Nat) : Prop where
  distinct : ∀ e ∈ g, rank e.1 ≠ rank e.2
  oneParent : ∀ v x y, x ∈ Pivot.neighbors g v → y ∈ Pivot.neighbors g v →
    rank x < rank v → rank y < rank v → x = y

theorem Ranked.mono {g h : Edges} {rank : Nat → Nat} (ok : Ranked g rank) (sub : h ⊆ g) : Ranked h rank := by
  have move {a b : Nat} (t : a ∈ Pivot.neighbors h b) : a ∈ Pivot.neighbors g b :=
    Pivot.neighbors_iff.mpr ((Pivot.neighbors_iff.mp t).imp (sub ·) (sub ·))
  exact ⟨fun _ he => ok.distinct _ (sub he),
    fun v x y hx hy lx ly => ok.oneParent v x y (move hx) (move hy) lx ly⟩

theorem Ranked.has_leaf {g : Edges} {rank : Nat → Nat} (ok : Ranked g rank) (nonempty : g ≠ []) :
    ∃ v ∈ vertices g, ∃ u, IsLeaf g v u := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil g nonempty
  have first : e.1 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inl rfl⟩
  let levels := (vertices g).toFinset.image rank
  have live : levels.Nonempty :=
    ⟨rank e.1,Finset.mem_image.mpr ⟨e.1,List.mem_toFinset.mpr first,rfl⟩⟩
  obtain ⟨v,hv,top⟩ := Finset.mem_image.mp (Finset.max'_mem levels live)
  have largest (x : Nat) (hx : x ∈ vertices g) : rank x ≤ rank v := by
    rw [top]
    exact Finset.le_max' levels _ (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩)
  obtain ⟨incident,there,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hv)
  have hasNeighbor : ∃ u, u ∈ Pivot.neighbors g v := by
    rcases side with rfl | rfl
    · exact ⟨incident.2,Pivot.neighbors_iff.mpr (.inl there)⟩
    · exact ⟨incident.1,Pivot.neighbors_iff.mpr (.inr there)⟩
  have smaller (x : Nat) (hx : x ∈ Pivot.neighbors g v) : rank x < rank v := by
    rcases Pivot.neighbors_iff.mp hx with forward | backward
    · exact lt_of_le_of_ne (largest x (vertices_iff.mpr ⟨(v,x),forward,.inr rfl⟩)) (ok.distinct _ forward).symm
    · exact lt_of_le_of_ne (largest x (vertices_iff.mpr ⟨(x,v),backward,.inl rfl⟩)) (ok.distinct _ backward)
  obtain ⟨u,neighbor⟩ := hasNeighbor
  have all (x : Nat) (hx : x ∈ Pivot.neighbors g v) : x = u :=
    ok.oneParent v x u hx neighbor (smaller x hx) (smaller u neighbor)
  have noneOther : Pivot.neighbors g v = [u] := by
    have count := (Pivot.neighbors_nodup g v).length_le_of_subset
      (l₂ := [u]) (fun x hx => List.mem_singleton.mpr (all x hx))
    cases list : Pivot.neighbors g v with
    | nil => simp [list] at neighbor
    | cons x tail =>
      cases tail with
      | nil =>
        have eq : u = x := by simpa [list] using neighbor
        exact congrArg (fun z => [z]) eq.symm
      | cons y tail => simp [list] at count
  exact ⟨v,List.mem_toFinset.mp hv,u,fun h => (Nat.ne_of_lt (smaller u neighbor)) (congrArg rank h.symm),noneOther⟩

theorem ranked_exhausts {q r : WeightedQuery} {rank : Nat → Nat} (ok : Ranked q.1.1 rank)
    (finished : reduce q = some r) : r.1.1 = [] := by
  by_contra remains
  have inherits := ok.mono (reduced_sublist finished).subset
  obtain ⟨v,hv,u,tip⟩ := inherits.has_leaf remains
  exact (find_leaf_none r.1.1).mp (reduced_no_leaf finished) v hv u tip

theorem ranked_available {q : WeightedQuery} {rank : Nat → Nat} (ok : Ranked q.1.1 rank) :
    (solve q).isSome = true := by
  cases done : reduce q with
  | none => simp [solve,done]
  | some r => simp [solve,done,ranked_exhausts ok done]

def path (k : Nat) : Edges := (List.range k).map (fun i => (i,i+1))

theorem path_ranked (k : Nat) : Ranked (path k) id := by
  have earlier {v x : Nat} (present : x ∈ Pivot.neighbors (path k) v) (less : x < v) : v = x+1 := by
    rcases Pivot.neighbors_iff.mp present with forward | backward
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp forward
      simp only [Prod.mk.injEq] at eq
      omega
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp backward
      simp only [Prod.mk.injEq] at eq
      omega
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    simp
  · intro v x y hx hy lx ly
    have a := earlier hx lx
    have b := earlier hy ly
    omega

open RookDemandQuotient.Lower (arms arm_mem)

def armRank (k x : Nat) : Nat := if x < k then 2 else if x < 2*k then 1 else 0

private theorem arm_levels {k i : Nat} (hi : i < k) :
    armRank k i = 2 ∧ armRank k (k+i) = 1 ∧ armRank k (2*k) = 0 := by
  simp [armRank,hi,show ¬ k+i < k by omega,show k+i < 2*k by omega,show ¬ 2*k < k by omega]

private theorem inward {k v x : Nat} (h : x ∈ Pivot.neighbors (arms k) v)
    (smaller : armRank k x < armRank k v) : (v < k ∧ x = k+v) ∨ (k ≤ v ∧ x = 2*k) := by
  rcases Pivot.neighbors_iff.mp h with forward | backward
  · obtain ⟨i,hi,near | far⟩ := arm_mem.mp forward
    · simp only [Prod.mk.injEq] at near
      exact .inl ⟨by omega,by omega⟩
    · simp only [Prod.mk.injEq] at far
      exact .inr ⟨by omega,far.2⟩
  · obtain ⟨i,hi,near | far⟩ := arm_mem.mp backward
    · simp only [Prod.mk.injEq] at near
      rw [near.1,near.2,(arm_levels hi).1,(arm_levels hi).2.1] at smaller
      omega
    · simp only [Prod.mk.injEq] at far
      rw [far.1,far.2,(arm_levels hi).2.1,(arm_levels hi).2.2] at smaller
      omega

theorem arms_ranked (k : Nat) : Ranked (arms k) (armRank k) := by
  constructor
  · intro e he
    obtain ⟨i,hi,rfl | rfl⟩ := arm_mem.mp he
    · simp [(arm_levels hi).1,(arm_levels hi).2.1]
    · simp [(arm_levels hi).2.1,(arm_levels hi).2.2]
  · intro v x y hx hy lx ly
    rcases inward hx lx with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases inward hy ly with ⟨c,d⟩ | ⟨c,d⟩ <;> omega

theorem arms_available (k : Nat) (weights : Edges) (budget : Nat) :
    (solve ((arms k,weights),budget)).isSome = true :=
  ranked_available (arms_ranked k)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.LeafCredit
