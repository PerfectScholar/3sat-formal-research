import ResidualNAEQuadraticCliqueBalance

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance

open scoped BigOperators

set_option maxHeartbeats 1900000

def Frustrated (keys : Finset Key) : Prop := ∀ a : Nat → Bool, ∃ r ∈ keys, a r.1 = a r.2

private theorem two_edges_fit {p q : Key} (hp : p.1 < p.2) (hq : q.1 < q.2) :
    ∃ a : Nat → Bool, a p.1 ≠ a p.2 ∧ a q.1 ≠ a q.2 := by
  by_cases contact : p.1 = q.2
  · refine ⟨fun v => v == p.1,?_⟩
    have po : p.2 ≠ q.2 := by omega
    simp [po,hq.ne,contact]
  · by_cases reverse : q.1 = p.2
    · refine ⟨fun v => v == p.2,?_⟩
      have po : p.1 ≠ p.2 := hp.ne
      have qo : q.2 ≠ p.2 := by omega
      simp [po,qo,reverse]
    · refine ⟨fun v => (v == p.1) || (v == q.1),?_⟩
      simp [hp.ne.symm,hq.ne.symm,Ne.symm reverse,Ne.symm contact]

private theorem within_two {α : Type} [DecidableEq α] [Nonempty α] (s : Finset α) (h : s.card ≤ 2) :
    ∃ p q, s ⊆ {p,q} := by
  classical
  by_cases active : s.Nonempty
  · obtain ⟨p,hp⟩ := active
    have rest : (s.erase p).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hp]
      omega
    obtain ⟨q,hq⟩ := Finset.card_le_one_iff_subset_singleton.mp rest
    refine ⟨p,q,?_⟩
    intro x hx
    by_cases eq : x = p
    · exact Finset.mem_insert.mpr (.inl eq)
    · exact Finset.mem_insert.mpr (.inr (hq (Finset.mem_erase.mpr ⟨eq,hx⟩)))
  · obtain ⟨p⟩ := ‹Nonempty α›
    exact ⟨p,p,by rw [Finset.not_nonempty_iff_eq_empty.mp active]; exact Finset.empty_subset _⟩

theorem frustrated_card {s : Finset Key} (ordered : ∀ r ∈ s, r.1 < r.2) (h : Frustrated s) :
    3 ≤ s.card := by
  by_contra! small
  have two : s.card ≤ 2 := by omega
  obtain ⟨p,q,cover⟩ := within_two s two
  have forbid (a : Nat → Bool) (pFit : p ∈ s → a p.1 ≠ a p.2)
      (qFit : q ∈ s → a q.1 ≠ a q.2) : False := by
    obtain ⟨r,hr,bad⟩ := h a
    rcases Finset.mem_insert.mp (cover hr) with rfl | rest
    · exact pFit hr bad
    · have eq := Finset.mem_singleton.mp rest
      subst r
      exact qFit hr bad
  by_cases hp : p ∈ s
  · by_cases hq : q ∈ s
    · obtain ⟨a,aP,aQ⟩ := two_edges_fit (ordered p hp) (ordered q hq)
      exact forbid a (fun _ => aP) (fun _ => aQ)
    · obtain ⟨a,aP,_⟩ := two_edges_fit (ordered p hp) (ordered p hp)
      exact forbid a (fun _ => aP) (fun h => (hq h).elim)
  · by_cases hq : q ∈ s
    · obtain ⟨a,aQ,_⟩ := two_edges_fit (ordered q hq) (ordered q hq)
      exact forbid a (fun h => (hp h).elim) (fun _ => aQ)
    · exact forbid (fun _ => false) (fun h => (hp h).elim) (fun h => (hq h).elim)

def charge (allocation : Finset (Finset Key)) (price : Finset Key → ℚ) : ℚ :=
  ∑ s ∈ allocation, price s

def load (allocation : Finset (Finset Key)) (price : Finset Key → ℚ) (r : Key) : ℚ :=
  ∑ s ∈ allocation, if r ∈ s then price s else 0

theorem fractional_packing_ceiling {edges : Finset Key} (ordered : ∀ r ∈ edges, r.1 < r.2)
    {allocation : Finset (Finset Key)} {price : Finset Key → ℚ} {cap : Key → ℚ}
    (valid : ∀ s ∈ allocation, s ⊆ edges ∧ Frustrated s)
    (nonnegative : ∀ s ∈ allocation, 0 ≤ price s)
    (budget : ∀ r ∈ edges, load allocation price r ≤ cap r) :
    3*charge allocation price ≤ ∑ r ∈ edges, cap r := by
  have swap : (∑ r ∈ edges, load allocation price r) =
      ∑ s ∈ allocation, (s.card : ℚ)*price s := by
    unfold load
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    have inside := (valid s hs).1
    have filter : edges.filter (fun r => r ∈ s) = s := by
      ext r
      exact ⟨fun hr => (Finset.mem_filter.mp hr).2,fun hr => Finset.mem_filter.mpr ⟨inside hr,hr⟩⟩
    rw [← Finset.sum_filter,filter]
    simp
  calc
    3*charge allocation price = ∑ s ∈ allocation, 3*price s := by rw [charge,Finset.mul_sum]
    _ ≤ ∑ s ∈ allocation, (s.card : ℚ)*price s := by
      apply Finset.sum_le_sum
      intro s hs
      have enough := frustrated_card (fun r hr => ordered r ((valid s hs).1 hr)) ((valid s hs).2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast enough) (nonnegative s hs)
    _ = ∑ r ∈ edges, load allocation price r := swap.symm
    _ ≤ ∑ r ∈ edges, cap r := Finset.sum_le_sum budget

theorem seven_ceiling {allocation : Finset (Finset Key)} {price : Finset Key → ℚ}
    (valid : ∀ s ∈ allocation, s ⊆ distinctOrdered (List.range 7) ∧ Frustrated s)
    (nonnegative : ∀ s ∈ allocation, 0 ≤ price s)
    (budget : ∀ r ∈ distinctOrdered (List.range 7), load allocation price r ≤ 2) :
    charge allocation price ≤ 14 := by
  have limit := fractional_packing_ceiling (fun _ hr => ordered_keys List.nodup_range hr) valid nonnegative budget
  have slots : (distinctOrdered (List.range 7)).card = 21 := by decide +kernel
  have exactCap : (∑ r ∈ distinctOrdered (List.range 7), (2 : ℚ)) = 42 := by norm_num [slots]
  rw [exactCap] at limit
  linarith

#print axioms frustrated_card
#print axioms fractional_packing_ceiling
#print axioms seven_ceiling

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance
