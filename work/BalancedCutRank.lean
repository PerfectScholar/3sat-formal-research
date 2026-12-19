import InducedMatchingRank
import AffineStreamOrderLower

/-! Degree and balanced edge cuts give an order-independent lower bound. -/
namespace BalancedCutRank

open Finset LinearResidualOrder InducedMatchingRank

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def neighbors (v : V) : Finset V := univ.filter (G.Adj v)

def crossing (seen : Finset V) : Finset (V × V) :=
  univ.filter fun e => e.1 ∈ seen ∧ e.2 ∉ seen ∧ G.Adj e.1 e.2

theorem mem_crossing {seen : Finset V} {e : V × V} :
    e ∈ crossing G seen ↔ e.1 ∈ seen ∧ e.2 ∉ seen ∧ G.Adj e.1 e.2 := by
  simp [crossing]

def outsideNeighbors (seen : Finset V) : Finset V := (crossing G seen).image Prod.snd

theorem mem_outsideNeighbors {seen : Finset V} {v : V} :
    v ∈ outsideNeighbors G seen ↔ v ∉ seen ∧ ∃ u ∈ seen, G.Adj u v := by
  constructor
  · intro member
    obtain ⟨⟨u, w⟩, present, eq⟩ := mem_image.mp member
    change w = v at eq
    subst w
    obtain ⟨left, out, adj⟩ := (mem_crossing G).mp present
    exact ⟨out, u, left, adj⟩
  · rintro ⟨out, u, left, adj⟩
    exact mem_image.mpr ⟨(u, v), (mem_crossing G).mpr ⟨left, out, adj⟩, rfl⟩

theorem outsideNeighbors_card (seen : Finset V) :
    (outsideNeighbors G seen).card ≤ (crossing G seen).card :=
  card_image_le

private def closed (u : V) : Finset V := insert u (neighbors G u)

private theorem mem_closed {u v : V} : v ∈ closed G u ↔ u = v ∨ G.Adj u v := by
  simp [closed, neighbors, eq_comm]

private def touches (e : V × V) : Finset V := closed G e.1 ∪ closed G e.2

private def endpoint (e : V × V) (side : Bool) : V := bitEndpoint Prod.fst Prod.snd e side

private theorem mem_touches {e : V × V} {v : V} :
    v ∈ touches G e ↔ ∃ side, endpoint e side = v ∨ G.Adj (endpoint e side) v := by
  constructor
  · intro present
    rcases mem_union.mp present with left | right
    · exact ⟨false, (mem_closed G).mp left⟩
    · exact ⟨true, (mem_closed G).mp right⟩
  · rintro ⟨side, near⟩
    cases side
    · exact mem_union_left _ ((mem_closed G).mpr near)
    · exact mem_union_right _ ((mem_closed G).mpr near)

private def conflict (a b : V × V) : Prop :=
  b.1 ∈ touches G a ∨ b.2 ∈ touches G a

private instance : DecidableRel (conflict G) := fun a b =>
  inferInstanceAs (Decidable (b.1 ∈ touches G a ∨ b.2 ∈ touches G a))

private theorem conflict_iff {a b : V × V} :
    conflict G a b ↔
      ∃ s t, endpoint a s = endpoint b t ∨ G.Adj (endpoint a s) (endpoint b t) := by
  constructor
  · rintro (left | right)
    · obtain ⟨s, near⟩ := (mem_touches G).mp left
      exact ⟨s, false, near⟩
    · obtain ⟨s, near⟩ := (mem_touches G).mp right
      exact ⟨s, true, near⟩
  · rintro ⟨s, t, near⟩
    cases t
    · exact Or.inl ((mem_touches G).mpr ⟨s, near⟩)
    · exact Or.inr ((mem_touches G).mpr ⟨s, near⟩)

private theorem conflict_refl (a : V × V) : conflict G a a :=
  (conflict_iff G).mpr ⟨false, false, Or.inl rfl⟩

private theorem conflict_symm {a b : V × V} (h : conflict G a b) : conflict G b a := by
  obtain ⟨s, t, near⟩ := (conflict_iff G).mp h
  exact (conflict_iff G).mpr ⟨t, s, near.imp Eq.symm (G.adj_comm _ _).mp⟩

private def incident (seen : Finset V) (v : V) : Finset (V × V) :=
  (crossing G seen).filter fun e => e.1 = v ∨ e.2 = v

private theorem incident_card (seen : Finset V) (v : V) :
    (incident G seen v).card ≤ (neighbors G v).card := by
  have crossingFacts {e : V × V} (h : e ∈ incident G seen v) :=
    (mem_crossing G).mp (mem_filter.mp h).1
  by_cases inside : v ∈ seen
  · have first {e : V × V} (h : e ∈ incident G seen v) : e.1 = v :=
      (mem_filter.mp h).2.resolve_right (fun eq => (crossingFacts h).2.1 (eq ▸ inside))
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      have adj := (crossingFacts he).2.2
      rw [first he] at adj
      exact mem_filter.mpr ⟨mem_univ _, adj⟩
    · intro e he f hf eq
      exact Prod.ext ((first he).trans (first hf).symm) eq
  · have second {e : V × V} (h : e ∈ incident G seen v) : e.2 = v :=
      (mem_filter.mp h).2.resolve_left (fun eq => inside (eq ▸ (crossingFacts h).1))
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      have adj := (crossingFacts he).2.2
      rw [second he] at adj
      exact mem_filter.mpr ⟨mem_univ _, (G.adj_comm _ _).mp adj⟩
    · intro e he f hf eq
      exact Prod.ext eq ((second he).trans (second hf).symm)

def cap (D : Nat) : Nat := 2 * (D + 1) * D

private theorem conflicts_card (D : Nat) (degree : ∀ v, (neighbors G v).card ≤ D)
    (seen : Finset V) (e : V × V) :
    ((crossing G seen).filter (conflict G e)).card ≤ cap D := by
  have cover : (crossing G seen).filter (conflict G e) ⊆
      (touches G e).biUnion (incident G seen) := by
    intro f hf
    obtain ⟨cross, hit⟩ := mem_filter.mp hf
    rcases hit with left | right
    · exact mem_biUnion.mpr ⟨f.1, left, mem_filter.mpr ⟨cross, Or.inl rfl⟩⟩
    · exact mem_biUnion.mpr ⟨f.2, right, mem_filter.mpr ⟨cross, Or.inr rfl⟩⟩
  have closedSize (v : V) : (closed G v).card ≤ D + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (degree v) 1)
  have touched : (touches G e).card ≤ 2 * (D + 1) := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (closedSize e.1) (closedSize e.2))
  exact (card_le_card cover).trans
    ((card_biUnion_le_card_mul _ _ D (fun v _ => (incident_card G seen v).trans (degree v))).trans
      (Nat.mul_le_mul_right D touched))

private def matchingOf (seen : Finset V) (edges : Finset (V × V)) (chosen : edges ⊆ crossing G seen)
    (independent : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → ¬ conflict G a b) :
    CrossingMatching G seen ↥edges where
  left a := a.val.1
  right a := a.val.2
  left_inj := by
    intro a b equal
    apply Subtype.ext
    by_contra distinct
    exact independent _ a.property _ b.property distinct
      ((conflict_iff G).mpr ⟨false, false, Or.inl equal⟩)
  right_inj := by
    intro a b equal
    apply Subtype.ext
    by_contra distinct
    exact independent _ a.property _ b.property distinct
      ((conflict_iff G).mpr ⟨true, true, Or.inl equal⟩)
  left_seen a := ((mem_crossing G).mp (chosen a.property)).1
  right_unseen a := ((mem_crossing G).mp (chosen a.property)).2.1
  adjacent a := ((mem_crossing G).mp (chosen a.property)).2.2
  no_other := by
    intro a b s t adj
    apply Subtype.ext
    by_contra distinct
    exact independent _ a.property _ b.property distinct
      ((conflict_iff G).mpr ⟨s, t, Or.inr adj⟩)

theorem crossing_rank_lower (D : Nat) (degree : ∀ v, (neighbors G v).card ≤ D)
    (seen : Finset V) :
    2 ^ ((crossing G seen).card / cap D) ≤ cutRank (residual (indicator G) seen) := by
  obtain ⟨edges, chosen, independent, count⟩ := AffineStreamOrderLower.greedy_conflict_bound
    (conflict G) (conflict_refl G) (fun {_ _} h => conflict_symm G h) (cap D) (crossing G seen)
    (fun e _ => conflicts_card G D degree seen e)
  have lower := crossing_matching_rank G seen (matchingOf G seen edges chosen independent)
  rw [Fintype.card_coe] at lower
  have enough : (crossing G seen).card / cap D ≤ edges.card := by
    apply Nat.div_le_of_le_mul
    simpa only [Nat.mul_comm] using count
  exact (Nat.pow_le_pow_right (by decide) enough).trans lower

theorem balanced_rank_lower (D minimum : Nat)
    (degree : ∀ v, (neighbors G v).card ≤ D)
    (expands : ∀ seen : Finset V, seen.card = Fintype.card V / 2 → minimum ≤ (crossing G seen).card)
    (order : List V) (nodup : order.Nodup) (complete : ∀ v, v ∈ order) :
    2 ^ (minimum / cap D) ≤
      cutRank (residual (indicator G) (after ∅ (order.take (Fintype.card V / 2)))) := by
  have full : order.toFinset = univ := eq_univ_iff_forall.mpr (fun v => List.mem_toFinset.mpr (complete v))
  have size : order.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup nodup, full, card_univ]
  rw [after_eq_union, union_empty]
  let seen := (order.take (Fintype.card V / 2)).toFinset
  have half : seen.card = Fintype.card V / 2 := by
    dsimp [seen]
    rw [List.toFinset_card_of_nodup (nodup.take), List.length_take, size, min_eq_left (Nat.div_le_self _ _)]
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (expands seen half))).trans
    (crossing_rank_lower G D degree seen)

end BalancedCutRank

#print axioms BalancedCutRank.crossing_rank_lower
#print axioms BalancedCutRank.balanced_rank_lower
