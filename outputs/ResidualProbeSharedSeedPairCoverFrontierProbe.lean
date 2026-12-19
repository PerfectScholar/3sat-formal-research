import ResidualProbeSharedSeedPairCoverFrontierGadget

/-! A shorter frontier can replace the interior, with fresh binary vertex names. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier

open Cslib.Logic.PL Cslib.Complexity
open CoverPlateau (ports score)
open TwinQuotient (WeightedQuery readWeight weightedWithin)

def nextName (g : Edges) : Nat := (vertices g).foldl max 0 + 1

theorem nextName_gt {g : Edges} {x : Nat} (h : x ∈ vertices g) : x < nextName g := by
  have maximum (xs : List Nat) (seed : Nat) :
      seed ≤ xs.foldl max seed ∧ ∀ y ∈ xs, y ≤ xs.foldl max seed := by
    induction xs generalizing seed with
    | nil => simp
    | cons z tail ih =>
      have step := ih (max seed z)
      refine ⟨(Nat.le_max_left ..).trans step.1,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | member
      · exact (Nat.le_max_right ..).trans step.1
      · exact step.2 _ member
  exact Nat.lt_succ_of_le ((maximum (vertices g) 0).2 x h)

def label (rs : Choices) (first : Nat) : NamedChoices :=
  rs.zipIdx.map fun r => (first+r.2,r.1)

theorem label_choices (rs : Choices) (first : Nat) : (label rs first).map Prod.snd = rs := by
  simpa only [label,List.map_map,Function.comp_def] using List.zipIdx_map_fst 0 rs

theorem label_length (rs : Choices) (first : Nat) : (label rs first).length = rs.length := by
  simp [label]

theorem label_proper {g : Edges} {xs : List Nat} {rs : Choices}
    (external : ∀ r ∈ rs, r.1 ⊆ ports g xs) : Proper g xs (label rs (nextName g)) := by
  refine ⟨?_,?_,?_⟩
  · have unique := (List.nodup_zipIdx_map_snd rs).map
      (show Function.Injective (fun i : Nat => nextName g+i) by
        intro a b h
        change nextName g+a = nextName g+b at h
        omega)
    simpa only [label,names,List.map_map,Function.comp_def] using unique
  · intro i key active
    obtain ⟨r,hr,rfl⟩ := mem_ids.mp key
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    have hi := nextName_gt active
    change nextName g + p.2 < nextName g at hi
    omega
  · intro r hr
    apply external r.2
    rw [← label_choices rs (nextName g)]
    exact List.mem_map_of_mem hr

def sumGains (rs : NamedChoices) : Nat := (rs.map fun r => r.2.2).sum

theorem total_eq {table : Edges} {rs : NamedChoices} (unique : (names rs).Nodup) :
    total table rs = sumGains rs := by
  change (∑ x ∈ (names rs).toFinset, readWeight (retable table rs) x) = sumGains rs
  rw [List.sum_toFinset (readWeight (retable table rs)) unique]
  unfold sumGains
  rw [names,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left fun r hr => read_named unique hr

abbrev PricedChoices := Nat × Choices

def priceChoices (p : CoverPlateau.Inputs × Nat) : PricedChoices :=
  (p.2,frontier (p.1.2.1.map fun r => (conflicts p.1.1.1 p.1.1.2 r.1,p.2-r.2)))

def prepare (cap : Nat) (q : WeightedQuery) (xs : List Nat) : PricedChoices :=
  let source := CoverPlateau.prepare cap q xs
  priceChoices (source,CoverPlateau.highCost source)

theorem prepared_exact {cap : Nat} {q : WeightedQuery} {xs : List Nat}
    (distinct : xs.Nodup) (fits : xs.length ≤ cap) :
    Certified q xs (prepare cap q xs).1 (prepare cap q xs).2 := by
  intro o d
  change Saves (frontier (savingsRows cap q xs)) o d ↔ _
  exact (frontier_exact _ _ _).trans (savings_certified distinct fits o d)

theorem prepared_ports {cap : Nat} {q : WeightedQuery} {xs : List Nat} {r : Choice}
    (present : r ∈ (prepare cap q xs).2) : r.1 ⊆ ports q.1.1 xs := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp (mem_frontier.mp present).1
  exact fun _ h => (mem_conflicts.mp h).1

def rewrite (q : WeightedQuery) (xs : List Nat) (rs : NamedChoices) (high : Nat) : WeightedQuery :=
  ((Pivot.drop q.1.1 xs ++ gadget rs,retable q.1.2 rs),q.2+sumGains rs-high)

theorem rewrite_eq (q : WeightedQuery) (xs : List Nat) (rs : NamedChoices) (high : Nat)
    (unique : (names rs).Nodup) : rewrite q xs rs high = reduced q xs rs high := by
  unfold rewrite reduced
  rw [total_eq unique]

def emit (q : WeightedQuery) (xs : List Nat) (p : PricedChoices) : Option WeightedQuery :=
  if p.2.length < xs.length then
    let rs := label p.2 (nextName q.1.1)
    some (if p.1 ≤ q.2+sumGains rs then rewrite q xs rs p.1 else WeightedTwins.rejected)
  else none

def offer (cap : Nat) (q : WeightedQuery) (region : List Nat) : Option WeightedQuery :=
  let xs := region.dedup
  if decide (2 ≤ xs.length) && decide (xs.length ≤ cap) && contained xs (vertices q.1.1) then
    emit q xs (prepare cap q xs)
  else none

theorem offer_exact {cap : Nat} {q next : WeightedQuery} {region : List Nat}
    (h : offer cap q region = some next) : weightedWithin q ↔ weightedWithin next := by
  let xs := region.dedup
  let p := prepare cap q xs
  let rs := label p.2 (nextName q.1.1)
  change (if decide (2 ≤ xs.length) && decide (xs.length ≤ cap) &&
    contained xs (vertices q.1.1) then emit q xs p else none) = some next at h
  split at h <;> rename_i guard
  · have size : (2 ≤ xs.length ∧ xs.length ≤ cap) ∧ xs.toFinset ⊆ (vertices q.1.1).toFinset := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq,contained_iff] using guard
    have proper : Proper q.1.1 xs rs := label_proper (fun _ h => prepared_ports h)
    have correct : Certified q xs p.1 (rs.map Prod.snd) := by
      change Certified q xs p.1 ((label p.2 _).map Prod.snd)
      rw [label_choices]
      exact prepared_exact (List.nodup_dedup _) size.1.2
    have exactBudget := reduction_exact q proper correct
    change emit q xs p = some next at h
    unfold emit at h
    split at h <;> rename_i smaller
    · change some (if p.1 ≤ q.2+sumGains rs then rewrite q xs rs p.1 else WeightedTwins.rejected) =
        some next at h
      rw [← Option.some.inj h,exactBudget,← total_eq (table := q.1.2) proper.unique]
      by_cases room : p.1 ≤ q.2 + total q.1.2 rs
      · simp [room,rewrite_eq q xs rs p.1 proper.unique]
      · simp [room,WeightedTwins.rejected_false]
    · contradiction
  · contradiction

theorem replacement_decreases {q : WeightedQuery} {xs : List Nat} {rs : NamedChoices} {high : Nat}
    (proper : Proper q.1.1 xs rs) (inside : xs.toFinset ⊆ (vertices q.1.1).toFinset)
    (distinct : xs.Nodup) (shorter : rs.length < xs.length) :
    (vertices (rewrite q xs rs high).1.1).toFinset.card < (vertices q.1.1).toFinset.card := by
  let outside := (vertices q.1.1).toFinset \ xs.toFinset
  have sub : (vertices (rewrite q xs rs high).1.1).toFinset ⊆ outside ∪ ids rs := by
    intro x hx
    obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hx)
    change e ∈ Pivot.drop q.1.1 xs ++ gadget rs at he
    rcases List.mem_append.mp he with old | new
    · obtain ⟨before,first,second⟩ := Pivot.drop_iff.mp old
      apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,before,side⟩),?_⟩
      exact side.elim (fun eq => eq ▸ (fun h => first (List.mem_toFinset.mp h)))
        (fun eq => eq ▸ (fun h => second (List.mem_toFinset.mp h)))
    · obtain ⟨a,b⟩ := e
      rcases List.mem_append.mp new with c | l
      · have ⟨first,second,_⟩ := mem_clique.mp c
        exact Finset.mem_union_right _ (side.elim (· ▸ first) (· ▸ second))
      · obtain ⟨r,hr,rfl,hb⟩ := mem_links.mp l
        rcases side with rfl | rfl
        · exact Finset.mem_union_right _ (mem_ids.mpr ⟨r,hr,rfl⟩)
        · have port := proper.external _ hr hb
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨List.mem_toFinset.mpr (List.mem_filter.mp port).1,
              fun h => (CoverPlateau.mem_ports.mp port).1 (List.mem_toFinset.mp h)⟩)
  have below := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have cardNames : (ids rs).card ≤ rs.length :=
    (List.toFinset_card_le _).trans_eq (List.length_map ..)
  have cardOutside : outside.card = (vertices q.1.1).toFinset.card - xs.length := by
    dsimp [outside]
    rw [Finset.card_sdiff_of_subset inside,List.toFinset_card_of_nodup distinct]
  have fits : xs.length ≤ (vertices q.1.1).toFinset.card := by
    rw [← List.toFinset_card_of_nodup distinct]
    exact Finset.card_le_card inside
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier
