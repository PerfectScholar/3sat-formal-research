import ResidualProbeSharedSeedPairCoverCliqueRungMasks

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs

open Cslib.Logic.PL Cslib.Complexity
open TwinQuotient (WeightedQuery readWeight weightedWithin)

theorem mem_lane {ns : List Nat} {x y : Nat} :
    (x,y) ∈ lane ns ↔ x ∈ ns ∧ y ∈ ns ∧ x ≠ y := by
  constructor
  · intro h
    obtain ⟨a,ha,one⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp one
    obtain ⟨inside,away⟩ := List.mem_filter.mp hb
    cases eq
    exact ⟨ha,inside,bne_iff_ne.mp away⟩
  · rintro ⟨hx,hy,ne⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,bne_iff_ne.mpr ne⟩)⟩

theorem graph_endpoints {rs : Edges} {e : Nat × Nat} (inside : e ∈ graph rs) :
    e.1 ∈ labels rs ∧ e.2 ∈ labels rs := by
  rcases List.mem_append.mp inside with lanes | rung
  · rcases List.mem_append.mp lanes with onLeft | onRight
    · obtain ⟨first,second,_⟩ := mem_lane.mp onLeft
      exact ⟨labels_left first,labels_left second⟩
    · obtain ⟨first,second,_⟩ := mem_lane.mp onRight
      exact ⟨labels_right first,labels_right second⟩
  · exact ⟨List.mem_flatMap.mpr ⟨e,rung,by simp⟩,List.mem_flatMap.mpr ⟨e,rung,by simp⟩⟩

theorem graph_vertices {rs : Edges} {x : Nat} : x ∈ vertices (graph rs) ↔ x ∈ labels rs := by
  constructor
  · intro seen
    obtain ⟨e,he,side⟩ := vertices_iff.mp seen
    rcases side with rfl | rfl
    · exact (graph_endpoints he).1
    · exact (graph_endpoints he).2
  · intro seen
    obtain ⟨e,he,side⟩ := List.mem_flatMap.mp seen
    refine vertices_iff.mpr ⟨e,List.mem_append_right _ he,?_⟩
    simpa using side

theorem complement_legal {rs : Edges} {omitted : Finset Nat} (inLabels : omitted ⊆ (labels rs).toFinset) :
    Legal true true rs omitted ↔ edgeCover (graph rs) ((labels rs).toFinset \ omitted) := by
  constructor
  · rintro ⟨_,ls,rr,cross⟩ e he
    obtain ⟨xs,ys⟩ := graph_endpoints he
    have reaches : e.1 ∉ omitted ∨ e.2 ∉ omitted := by
      rcases List.mem_append.mp he with lanes | rung
      · rcases List.mem_append.mp lanes with onLeft | onRight
        · obtain ⟨first,second,away⟩ := mem_lane.mp onLeft
          by_cases omittedFirst : e.1 ∈ omitted
          · exact .inr (fun omittedSecond => away (ls.2 _ first omittedFirst _ second omittedSecond))
          · exact .inl omittedFirst
        · obtain ⟨first,second,away⟩ := mem_lane.mp onRight
          by_cases omittedFirst : e.1 ∈ omitted
          · exact .inr (fun omittedSecond => away (rr.2 _ first omittedFirst _ second omittedSecond))
          · exact .inl omittedFirst
      · exact cross e rung
    exact reaches.imp (fun no => Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr xs,no⟩)
      (fun no => Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ys,no⟩)
  · intro covered
    have survives (e : Nat × Nat) (he : e ∈ graph rs) : e.1 ∉ omitted ∨ e.2 ∉ omitted :=
      (covered e he).imp (fun h => (Finset.mem_sdiff.mp h).2) (fun h => (Finset.mem_sdiff.mp h).2)
    refine ⟨inLabels,⟨by simp,?_⟩,⟨by simp,?_⟩,?_⟩
    · intro x hx xMissing y hy yMissing
      by_contra ne
      have edge := List.mem_append_left (rs) (List.mem_append_left (lane (right rs))
        (mem_lane.mpr ⟨hx,hy,ne⟩))
      exact ((survives (x,y) edge).resolve_left (fun h => h xMissing)) yMissing
    · intro x hx xMissing y hy yMissing
      by_contra ne
      have edge := List.mem_append_left rs (List.mem_append_right (lane (left rs))
        (mem_lane.mpr ⟨hx,hy,ne⟩))
      exact ((survives (x,y) edge).resolve_left (fun h => h xMissing)) yMissing
    · exact fun e he => survives e (List.mem_append_right _ he)

def mass (prices : Edges) : Nat := (prices.map fun p => p.1 + p.2).sum

theorem mass_labels (w : Nat → Nat) (rs : Edges) :
    mass (weigh w rs) = ((labels rs).map w).sum := by
  induction rs with
  | nil => rfl
  | cons e rs ih =>
    have splitMass : mass (weigh w (e::rs)) = w e.1 + w e.2 + mass (weigh w rs) := rfl
    rw [splitMass,ih]
    simp [labels,Nat.add_assoc]

def affordable (prices : Edges) (budget : Nat) : Bool :=
  decide (mass prices ≤ (values prices).2.2 + budget)

theorem affordable_exact (rs : Edges) (simple : (labels rs).Nodup) (weights : Edges) (budget : Nat) :
    affordable (weigh (readWeight weights) rs) budget = true ↔
      weightedWithin ((graph rs,weights),budget) := by
  let w := readWeight weights
  let ns := (labels rs).toFinset
  let total := mass (weigh w rs)
  let best := (values (weigh w rs)).2.2
  have charge : (∑ x ∈ ns, w x) = total := by
    change (∑ x ∈ (labels rs).toFinset, readWeight weights x) = mass (weigh (readWeight weights) rs)
    rw [mass_labels]
    exact (CoverPlateau.listScore_eq weights simple).symm
  have opts : Best w (menus rs true true) best := values_best w simple true true
  change decide (total ≤ best + budget) = true ↔
    ∃ mask : Finset Nat, edgeCover (graph rs) mask ∧ (∑ x ∈ mask, w x) ≤ budget
  rw [decide_eq_true_eq]
  constructor
  · intro fits
    obtain ⟨skip,member,score⟩ := opts.1
    have included : skip ⊆ ns := menus_subset member
    have covered := (complement_legal included).mp ((menus_exact simple).mp member)
    have coverScore := Finset.sum_sdiff (f := w) included
    rw [charge,score] at coverScore
    exact ⟨ns \ skip,covered,by omega⟩
  · rintro ⟨selected,cover,cost⟩
    let skip := ns \ selected
    have included : skip ⊆ ns := Finset.sdiff_subset
    have choose : ns \ skip ⊆ selected := by
      intro x hx
      obtain ⟨used,avoids⟩ := Finset.mem_sdiff.mp hx
      by_contra missing
      exact avoids (Finset.mem_sdiff.mpr ⟨used,missing⟩)
    have coverSmall : edgeCover (graph rs) (ns \ skip) := by
      intro e he
      obtain ⟨xs,ys⟩ := graph_endpoints he
      have kept (x : Nat) (hx : x ∈ labels rs) (hs : x ∈ selected) :
          x ∈ ns \ skip := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hx,
            fun no => (Finset.mem_sdiff.mp no).2 hs⟩
      exact (cover e he).imp (kept e.1 xs) (kept e.2 ys)
    have menu := (menus_exact simple).mpr ((complement_legal included).mpr coverSmall)
    have cap := opts.2 skip menu
    have covers := (Finset.sum_le_sum_of_subset (f := w) choose).trans cost
    have sum := Finset.sum_sdiff (f := w) included
    rw [charge] at sum
    omega

def edgeIn (g : Edges) (e : Nat × Nat) : Bool :=
  g.contains e || g.contains (e.2,e.1)

def check (g rs : Edges) : Bool :=
  let ns := labels rs
  (ns.dedup.length == ns.length) &&
    ((g.all (edgeIn (graph rs))) && (graph rs).all (edgeIn g))

theorem check_distinct {g rs : Edges} (validated : check g rs = true) : (labels rs).Nodup := by
  have size : (labels rs).dedup.length = (labels rs).length :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp validated).1
  have equal := (List.dedup_sublist (labels rs)).eq_of_length size
  exact equal ▸ List.nodup_dedup _

private theorem cover_move {g h : Edges} {s : Finset Nat}
    (inc : g.all (edgeIn h) = true) (cover : edgeCover h s) : edgeCover g s := by
  intro e he
  have agrees := List.all_eq_true.mp inc e he
  rcases Bool.or_eq_true_iff.mp agrees with same | reverse
  · exact cover e (List.contains_iff_mem.mp same)
  · exact (cover (e.2,e.1) (List.contains_iff_mem.mp reverse)).symm

theorem check_cover {g rs : Edges} (validated : check g rs = true) (s : Finset Nat) :
    edgeCover g s ↔ edgeCover (graph rs) s := by
  obtain ⟨_,both⟩ := Bool.and_eq_true_iff.mp validated
  obtain ⟨forward,back⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨cover_move back,cover_move forward⟩

def decideWith (q : WeightedQuery) (rs : Edges) : Option Bool :=
  if check q.1.1 rs then some (affordable (weigh (readWeight q.1.2) rs) q.2) else none

theorem decideWith_exact {q : WeightedQuery} {rs : Edges} {answer : Bool}
    (found : decideWith q rs = some answer) : answer = true ↔ weightedWithin q := by
  unfold decideWith at found
  split at found <;> rename_i test
  · have same := Option.some.inj found
    rw [← same,affordable_exact rs (check_distinct test) q.1.2 q.2]
    exact ⟨fun ⟨s,valid,cost⟩ => ⟨s,(check_cover test s).mpr valid,cost⟩,
      fun ⟨s,valid,cost⟩ => ⟨s,(check_cover test s).mp valid,cost⟩⟩
  · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs
