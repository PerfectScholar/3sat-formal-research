import ResidualProbeSharedSeedPairCoverFactoredFixedPadding

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingEdge

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)
open FactoredRewrite.Partial.Closure

def edgePrice (table : Edges) (e : Nat × Nat) : Nat :=
  min (readWeight table e.1) (readWeight table e.2)

def contribution (e : Nat × Nat) (price x : Nat) : Nat :=
  if x = e.1 ∨ x = e.2 then 0 else price

-- The two extra entries are the maxima avoiding the two endpoints of the maximizing edge.
abbrev Summary := (Nat × Nat) × Nat × Nat × Nat

def empty : Summary := ((0,0),0,0,0)
def top (s : Summary) : Nat := s.2.1

def avoiding (s : Summary) (x : Nat) : Nat :=
  if x = s.1.1 then s.2.2.1 else if x = s.1.2 then s.2.2.2 else top s

def observe (s : Summary) (e : Nat × Nat) (price : Nat) : Summary :=
  if top s < price then
    (e,price,avoiding s e.1,avoiding s e.2)
  else
    (s.1,top s,
      max (avoiding s s.1.1) (contribution e price s.1.1),
      max (avoiding s s.1.2) (contribution e price s.1.2))

def summarize (q : WeightedQuery) : Summary :=
  q.1.1.foldl (fun s e => observe s e (edgePrice q.1.2 e)) empty

private def maximum (g : Edges) (price : Nat × Nat → Nat) : Nat := (g.map price).foldr max 0

private theorem maximum_push (g : Edges) (price : Nat × Nat → Nat) (e : Nat × Nat) :
    maximum (g ++ [e]) price = max (maximum g price) (price e) := by
  induction g with
  | nil => simp [maximum]
  | cons a tail ih =>
    change max (price a) (maximum (tail ++ [e]) price) = max (max (price a) (maximum tail price)) (price e)
    rw [ih,max_assoc]

private theorem maximum_le {g : Edges} {price : Nat × Nat → Nat} {b : Nat}
    (bounded : ∀ e ∈ g, price e ≤ b) : maximum g price ≤ b := by
  induction g with
  | nil => exact Nat.zero_le _
  | cons e rest ih =>
    exact max_le (bounded e (List.mem_cons_self ..)) (ih (fun t ht => bounded t (List.mem_cons_of_mem _ ht)))

private theorem member_le_maximum {g : Edges} {price : Nat × Nat → Nat} {e : Nat × Nat} (he : e ∈ g) :
    price e ≤ maximum g price := by
  induction g with
  | nil => simp at he
  | cons first tail ih =>
    rcases List.mem_cons.mp he with rfl | rest
    · exact le_max_left ..
    · exact (ih rest).trans (le_max_right ..)

theorem top_observe (s : Summary) (e : Nat × Nat) (price : Nat) :
    top (observe s e price) = max (top s) price := by
  by_cases rises : top s < price
  · rw [observe,ite_eq_left rises]
    exact (max_eq_right rises.le).symm
  · have stays : price ≤ top s := Nat.le_of_not_gt rises
    rw [observe,ite_eq_right rises]
    exact (max_eq_left stays).symm

theorem avoiding_observe (s : Summary) (e : Nat × Nat) (price x : Nat)
    (bounded : ∀ v, avoiding s v ≤ top s) :
    avoiding (observe s e price) x = max (avoiding s x) (contribution e price x) := by
  by_cases rises : top s < price
  · rw [observe,ite_eq_left rises]
    by_cases first : x = e.1
    · subst x
      simp [avoiding,contribution,top]
    · by_cases second : x = e.2
      · subst x
        simp [avoiding,contribution,first,top]
      · have affordable := (bounded x).trans rises.le
        simp only [avoiding,top] at affordable ⊢
        simp only [first,second,ite_false,contribution,false_or,max_eq_right affordable]
  · rw [observe,ite_eq_right rises]
    by_cases first : x = s.1.1
    · subst x
      conv_lhs => unfold avoiding
      rw [ite_eq_left rfl]
      rfl
    · by_cases second : x = s.1.2
      · subst x
        conv_lhs => unfold avoiding
        rw [ite_eq_right first,ite_eq_left rfl]
        rfl
      · have le : contribution e price x ≤ top s :=
          (show contribution e price x ≤ price by
            unfold contribution
            split
            · exact Nat.zero_le _
            · exact Nat.le_refl _).trans (Nat.le_of_not_gt rises)
        simp only [avoiding,first,second,ite_false]
        exact (max_eq_left le).symm

private def Valid (table : Edges) (processed : Edges) (s : Summary) : Prop :=
  top s = maximum processed (edgePrice table) ∧
  ∀ x, avoiding s x = maximum processed (fun e => contribution e (edgePrice table e) x)

private theorem valid_snoc {table processed : Edges} {s : Summary} (h : Valid table processed s)
    (e : Nat × Nat) : Valid table (processed ++ [e]) (observe s e (edgePrice table e)) := by
  refine ⟨by rw [top_observe,h.1,maximum_push],?_⟩
  intro x
  have bounded (v : Nat) : avoiding s v ≤ top s := by
    rw [h.1,h.2]
    apply maximum_le
    intro f hf
    exact (show contribution f (edgePrice table f) v ≤ edgePrice table f by
      unfold contribution
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _).trans (member_le_maximum hf)
  rw [avoiding_observe _ _ _ _ bounded,h.2,maximum_push]

private theorem summarize_valid (q : WeightedQuery) : Valid q.1.2 q.1.1 (summarize q) := by
  let folder := fun s e => observe s e (edgePrice q.1.2 e)
  have all (g : Edges) : Valid q.1.2 g (g.foldl folder empty) := by
    induction g using List.reverseRecOn with
    | nil =>
      refine ⟨rfl,?_⟩
      intro x
      by_cases zero : x = 0 <;> simp [maximum,avoiding,top,empty,zero]
    | append_singleton before e ih =>
      rw [List.foldl_append]
      exact valid_snoc ih e
  exact all q.1.1

theorem avoidance_is_maximum (q : WeightedQuery) (x : Nat) :
    (∀ e ∈ q.1.1, contribution e (edgePrice q.1.2 e) x ≤ avoiding (summarize q) x) ∧
    ∀ b, (∀ e ∈ q.1.1, contribution e (edgePrice q.1.2 e) x ≤ b) → avoiding (summarize q) x ≤ b := by
  rw [(summarize_valid q).2]
  exact ⟨fun _ he => member_le_maximum (price := fun e => contribution e (edgePrice q.1.2 e) x) he,
    fun _ all => maximum_le all⟩

theorem anchor_is_maximum (q : WeightedQuery) :
    (∀ e ∈ q.1.1, edgePrice q.1.2 e ≤ top (summarize q)) ∧
    ∀ b, (∀ e ∈ q.1.1, edgePrice q.1.2 e ≤ b) → top (summarize q) ≤ b := by
  rw [(summarize_valid q).1]
  exact ⟨fun _ he => member_le_maximum he,fun _ all => maximum_le all⟩

def excluded (q : WeightedQuery) : List Nat :=
  let state := summarize q
  (vertices q.1.1).filter (fun x => decide (q.2 < readWeight q.1.2 x + avoiding state x))

theorem excluded_iff (q : WeightedQuery) (x : Nat) :
    x ∈ excluded q ↔ x ∈ vertices q.1.1 ∧
      (q.2 < readWeight q.1.2 x ∨
        ∃ e ∈ q.1.1, x ≠ e.1 ∧ x ≠ e.2 ∧ q.2 < readWeight q.1.2 x + edgePrice q.1.2 e) := by
  simp only [excluded,List.mem_filter,decide_eq_true_eq]
  have spec := avoidance_is_maximum q x
  constructor
  · rintro ⟨active,over⟩
    refine ⟨active,?_⟩
    by_cases single : q.2 < readWeight q.1.2 x
    · exact .inl single
    · apply Or.inr
      by_contra missing
      have upper : ∀ e ∈ q.1.1, contribution e (edgePrice q.1.2 e) x ≤ q.2-readWeight q.1.2 x := by
        intro e he
        unfold contribution
        split
        · exact Nat.zero_le _
        · rename_i off
          have payable : readWeight q.1.2 x + edgePrice q.1.2 e ≤ q.2 := Nat.le_of_not_gt
            (fun bad => missing ⟨e,he,fun same => off (.inl same),fun same => off (.inr same),bad⟩)
          omega
      have cap := spec.2 _ upper
      omega
  · rintro ⟨active,single | ⟨e,he,first,second,over⟩⟩
    · exact ⟨active,single.trans_le (Nat.le_add_right ..)⟩
    · have cost := spec.1 e he
      simp [contribution,first,second] at cost
      exact ⟨active,over.trans_le (Nat.add_le_add_left cost _)⟩

theorem excluded_unselected {q : WeightedQuery} {selection : Finset Nat} {x : Nat}
    (hit : edgeCover q.1.1 selection) (budget : CoverPlateau.score q.1.2 selection ≤ q.2)
    (outside : x ∈ excluded q) : x ∉ selection := by
  intro selected
  have splitCost : CoverPlateau.score q.1.2 (selection.erase x) + readWeight q.1.2 x =
      CoverPlateau.score q.1.2 selection := Finset.sum_erase_add _ _ selected
  have bound : ∀ e ∈ q.1.1, contribution e (edgePrice q.1.2 e) x ≤
      CoverPlateau.score q.1.2 (selection.erase x) := by
    intro e he
    unfold contribution
    split
    · exact Nat.zero_le _
    · rename_i apart
      have single {y : Nat} (hy : y ∈ selection) (other : y ≠ x) :
          readWeight q.1.2 y ≤ CoverPlateau.score q.1.2 (selection.erase x) := by
        have seen := Finset.mem_erase.mpr ⟨other,hy⟩
        simpa only [CoverPlateau.score,Finset.sum_singleton] using
          Finset.sum_le_sum_of_subset (f := readWeight q.1.2) (Finset.singleton_subset_iff.mpr seen)
      exact (hit e he).elim
        (fun hy => (min_le_left ..).trans (single hy (fun eq => apart (.inl eq.symm))))
        (fun hy => (min_le_right ..).trans (single hy (fun eq => apart (.inr eq.symm))))
  have upper := (avoidance_is_maximum q x).2 _ bound
  have over : q.2 < readWeight q.1.2 x + avoiding (summarize q) x :=
    of_decide_eq_true (List.mem_filter.mp outside).2
  omega

theorem heavy_subset (q : WeightedQuery) : FixedPadding.heavyVertices q ⊆ excluded q := by
  intro x hx
  obtain ⟨live,heavy⟩ := List.mem_filter.mp hx
  exact (excluded_iff q x).mpr ⟨live,.inl (of_decide_eq_true heavy)⟩

def forced (q : WeightedQuery) : List Nat := FixedPadding.neighborsOf q.1.1 (excluded q)

def peel (q : WeightedQuery) : WeightedQuery := FixedPadding.commitPeel q (forced q)

theorem peel_exact (q : WeightedQuery) : weightedWithin (peel q) ↔ weightedWithin q := by
  apply FixedPadding.commitPeel_exact ((List.nodup_dedup _).filter _)
  intro s hit budget x hx
  have included := List.mem_toFinset.mp hx
  change x ∈ FixedPadding.neighborsOf q.1.1 (excluded q) at included
  simp only [FixedPadding.neighborsOf,List.mem_filter,List.any_eq_true,WeightedTwins.adjacent_iff] at included
  obtain ⟨_,y,hy,link⟩ := included
  have out := excluded_unselected hit budget hy
  exact link.elim (fun edge => (hit (x,y) edge).resolve_right out)
    (fun edge => (hit (y,x) edge).resolve_left out)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingEdge
