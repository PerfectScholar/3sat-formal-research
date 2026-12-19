import ResidualSemanticSupportPrivateWitnessFusionPermutation

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Permutation

open Join (Board Factor)
open Sparse (Pair)
open TwoTerminal (Names)

set_option maxHeartbeats 1600000
set_option maxRecDepth 18500

private def support (p : Pair) : Names := (p.1.1 ++ p.2.1).dedup

private theorem mem_support {p : Pair} {v : Nat} : v ∈ support p ↔ v ∈ p.1.1 ∨ v ∈ p.2.1 := by
  simp [support]

private theorem eligible_shared {p : Pair} (h : Peak.eligible p = true) :
    ∃ v, v ∈ p.1.1 ∧ v ∈ p.2.1 := by
  have live : Sparse.shared p.1 p.2 ≠ [] := by
    simp only [Peak.eligible, Bool.and_eq_true] at h
    have no := h.2
    intro empty
    simp [empty] at no
  obtain ⟨v, seen⟩ := List.exists_mem_of_ne_nil _ live
  exact ⟨v, Sparse.mem_shared.mp seen⟩

private theorem rest_replace {ts : Board} {p q : Pair}
    (separate : ∀ v ∈ support p, v ∉ support q) (qEligible : Peak.eligible q = true) :
    Sparse.rest (Sparse.replace ts p) q =
      Sparse.fuse (Sparse.boundary ts p) p :: Sparse.rest (Sparse.rest ts p) q := by
  let fused := Sparse.fuse (Sparse.boundary ts p) p
  obtain ⟨v, left, right⟩ := eligible_shared qEligible
  have unfused : v ∉ fused.1 := fun h =>
    separate v (mem_support.mpr (Sparse.mem_boundary.mp h).1) (mem_support.mpr (Or.inl left))
  have neL : fused ≠ q.1 := fun eq => unfused (eq ▸ left)
  have neR : fused ≠ q.2 := fun eq => unfused (eq ▸ right)
  change Sparse.rest (fused :: Sparse.rest ts p) q = fused :: Sparse.rest (Sparse.rest ts p) q
  simp [Sparse.rest, Join.remainder, neL, neR]

private theorem boundary_replace {ts : Board} {p q : Pair}
    (separate : ∀ v ∈ support p, v ∉ support q) (qEligible : Peak.eligible q = true) :
    Sparse.boundary (Sparse.replace ts p) q = Sparse.boundary ts q := by
  have rebuilt := rest_replace (ts := ts) separate qEligible
  unfold Sparse.boundary Join.common
  rw [rebuilt]
  apply List.filter_congr
  intro v qv
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.contains_iff_mem]
  have outside : v ∉ support p := fun h => separate v h qv
  constructor
  · rintro ⟨t, ht, on⟩
    rcases List.mem_cons.mp ht with rfl | tail
    · exact (outside (mem_support.mpr (Sparse.mem_boundary.mp on).1)).elim
    · obtain ⟨base, neL, neR⟩ := Sparse.mem_rest.mp tail
      exact ⟨t, Sparse.mem_rest.mpr ⟨(Sparse.mem_rest.mp base).1, neL, neR⟩, on⟩
  · rintro ⟨t, ht, on⟩
    obtain ⟨base, neL, neR⟩ := Sparse.mem_rest.mp ht
    have offL : t ≠ p.1 := fun eq => outside (mem_support.mpr (Or.inl (eq ▸ on)))
    have offR : t ≠ p.2 := fun eq => outside (mem_support.mpr (Or.inr (eq ▸ on)))
    have tail : t ∈ Sparse.rest (Sparse.rest ts p) q := Sparse.mem_rest.mpr
      ⟨Sparse.mem_rest.mpr ⟨base, offL, offR⟩, neL, neR⟩
    exact ⟨t, List.mem_cons_of_mem _ tail, on⟩

private theorem rest_swap (ts : Board) (p q : Pair) :
    Sparse.rest (Sparse.rest ts p) q = Sparse.rest (Sparse.rest ts q) p := by
  simp only [Sparse.rest, Join.remainder, List.filter_filter]
  apply List.filter_congr
  intro t _
  simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

theorem disjoint_fusions_commute {ts : Board} {p q : Pair}
    (separate : ∀ v, v ∈ p.1.1 ∨ v ∈ p.2.1 → ¬ (v ∈ q.1.1 ∨ v ∈ q.2.1))
    (pe : Peak.eligible p = true) (qe : Peak.eligible q = true) :
    (Sparse.replace (Sparse.replace ts p) q).Perm (Sparse.replace (Sparse.replace ts q) p) := by
  have pq : ∀ v ∈ support p, v ∉ support q :=
    fun v hp hq => separate v (mem_support.mp hp) (mem_support.mp hq)
  have qp : ∀ v ∈ support q, v ∉ support p := fun v hq hp => pq v hp hq
  change (Sparse.fuse (Sparse.boundary (Sparse.replace ts p) q) q ::
      Sparse.rest (Sparse.replace ts p) q).Perm
    (Sparse.fuse (Sparse.boundary (Sparse.replace ts q) p) p ::
      Sparse.rest (Sparse.replace ts q) p)
  rw [boundary_replace pq qe, boundary_replace qp pe, rest_replace pq qe, rest_replace qp pe, rest_swap ts p q]
  exact List.Perm.swap _ _ _

private theorem fusion_legal {ts : Board} {p : Pair} (l : p.1 ∈ ts) (r : p.2 ∈ ts)
    (eligible : Peak.eligible p = true) : Sparse.replace ts p ∈ Peak.legal ts :=
  List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨Join.mem_pairs.mpr ⟨l, r⟩, eligible⟩, rfl⟩)

private theorem after_other_fusion {ts : Board} {p q : Pair}
    (separate : ∀ v ∈ support p, v ∉ support q)
    (l : p.1 ∈ ts) (r : p.2 ∈ ts) (pe : Peak.eligible p = true) :
    Sparse.replace (Sparse.replace ts q) p ∈ Peak.legal (Sparse.replace ts q) := by
  obtain ⟨v, vl, vr⟩ := eligible_shared pe
  have disjointQ : ¬ (v ∈ q.1.1 ∨ v ∈ q.2.1) :=
    fun h => separate v (mem_support.mpr (Or.inl vl)) (mem_support.mpr h)
  have kept {t : Factor} (ht : t ∈ ts) (on : v ∈ t.1) : t ∈ Sparse.replace ts q :=
    List.mem_cons_of_mem _ (Sparse.mem_rest.mpr
      ⟨ht, fun eq => disjointQ (Or.inl (eq ▸ on)), fun eq => disjointQ (Or.inr (eq ▸ on))⟩)
  exact fusion_legal (kept l vl) (kept r vr) pe

theorem smaller_disjoint_fusion_first {ts : Board} {p q : Pair}
    (separate : ∀ v, v ∈ p.1.1 ∨ v ∈ p.2.1 → ¬ (v ∈ q.1.1 ∨ v ∈ q.2.1))
    (pl : p.1 ∈ ts) (pr : p.2 ∈ ts) (ql : q.1 ∈ ts) (qr : q.2 ∈ ts)
    (pe : Peak.eligible p = true) (qe : Peak.eligible q = true)
    (smaller : Peak.bits (Sparse.replace ts p) ≤ Peak.bits (Sparse.replace ts q)) :
    let first := Sparse.replace ts p
    let last := Sparse.replace first q
    let other := Sparse.replace ts q
    let otherLast := Sparse.replace other p
    first ∈ Peak.legal ts ∧ last ∈ Peak.legal first ∧
      other ∈ Peak.legal ts ∧ otherLast ∈ Peak.legal other ∧
      max (Peak.bits ts) (max (Peak.bits first) (Peak.bits last)) ≤
        max (Peak.bits ts) (max (Peak.bits other) (Peak.bits otherLast)) := by
  have pq : ∀ v ∈ support p, v ∉ support q :=
    fun v hp hq => separate v (mem_support.mp hp) (mem_support.mp hq)
  have qp : ∀ v ∈ support q, v ∉ support p := fun v hq hp => pq v hp hq
  refine ⟨fusion_legal pl pr pe, after_other_fusion qp ql qr qe, fusion_legal ql qr qe,
    after_other_fusion pq pl pr pe, ?_⟩
  simp only [bits_perm (disjoint_fusions_commute separate pe qe)]
  exact max_le_max (Nat.le_refl _) (max_le_max smaller (Nat.le_refl _))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Permutation
