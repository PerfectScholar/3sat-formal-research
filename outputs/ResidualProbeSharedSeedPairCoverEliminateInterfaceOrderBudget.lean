import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderFixture

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples

open TwinQuotient (weightedWithin readWeight)

set_option maxRecDepth 8192

private def endpoints (m : Edges) : List Nat := m.flatMap fun e => [e.1,e.2]

private theorem choose_matching (m : Edges) (s : Finset Nat) (distinct : (endpoints m).Nodup)
    (hit : ∀ e ∈ m, e.1 ∈ s ∨ e.2 ∈ s) :
    ∃ picked : Finset Nat, picked ⊆ s ∧ (∀ x ∈ picked, x ∈ endpoints m) ∧ picked.card = m.length := by
  induction m with
  | nil => exact ⟨∅,by simp,by simp,by simp⟩
  | cons e tail ih =>
    change ([e.1,e.2] ++ endpoints tail).Nodup at distinct
    obtain ⟨_,tailDistinct,separate⟩ := List.nodup_append.mp distinct
    obtain ⟨old,sub,inside,count⟩ := ih tailDistinct (fun x hx => hit x (List.mem_cons_of_mem _ hx))
    have head : ∃ v ∈ s, v ∈ [e.1,e.2] := by
      rcases hit e List.mem_cons_self with hx | hy
      · exact ⟨e.1,hx,by simp⟩
      · exact ⟨e.2,hy,by simp⟩
    obtain ⟨v,there,onHead⟩ := head
    have fresh : v ∉ old := fun h => separate v onHead v (inside v h) rfl
    refine ⟨insert v old,Finset.insert_subset_iff.mpr ⟨there,sub⟩,?_,?_⟩
    · intro x hx
      change x ∈ [e.1,e.2] ++ endpoints tail
      rcases Finset.mem_insert.mp hx with rfl | later
      · exact List.mem_append_left _ onHead
      · exact List.mem_append_right _ (inside x later)
    · rw [Finset.card_insert_of_notMem fresh,count,List.length_cons]

private theorem unit_weight {x : Nat} (hx : x ∈ vertices edges) :
    readWeight ((vertices edges).map (fun v => (v,1))) x = 1 := by
  let table := (vertices edges).map (fun v => (v,1))
  change readWeight table x = 1
  unfold readWeight
  cases found : table.find? (fun p => p.1 == x) with
  | none =>
    have entry : (x,1) ∈ table := List.mem_map_of_mem hx
    exact (List.find?_eq_none.mp found _ entry (by simp)).elim
  | some row =>
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    rfl

private def matching : Edges :=
  [(2,0),(3,1),(4,5),(6,7),(12,13),(14,15),(16,17),(22,23),(24,25),(26,27)]

theorem low_infeasible : ¬weightedWithin (query 9) := by
  rintro ⟨s,cover,budget⟩
  have present : matching.all edges.contains = true := by decide +kernel
  have unique : (endpoints matching).Nodup := by decide +kernel
  have included : matching ⊆ edges := fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp present _ h)
  obtain ⟨picked,sub,used,count⟩ := choose_matching matching s unique (fun e he => cover e (included he))
  have price : (∑ r ∈ picked, readWeight (query 9).1.2 r) = 10 := by
    calc
      _ = ∑ _ ∈ picked, (1 : Nat) := by
        apply Finset.sum_congr rfl
        intro r hr
        obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp (used r hr)
        have side : r = e.1 ∨ r = e.2 := by simpa using hr
        change readWeight ((vertices edges).map (fun v => (v,1))) r = 1
        exact unit_weight (vertices_iff.mpr ⟨e,included he,side⟩)
      _ = 10 := by simpa [matching] using count
  have lower := Finset.sum_le_sum_of_subset (f := fun r => readWeight (query 9).1.2 r) sub
  rw [price] at lower
  exact (by decide : ¬(10 : Nat) ≤ 9) (lower.trans budget)

private def chosen : Finset Nat := {1,7,2,4,17,12,14,27,22,24}

theorem high_feasible : weightedWithin (query 10) := by
  have hits : edges.all (fun e => decide (e.1 ∈ chosen ∨ e.2 ∈ chosen)) = true := by decide +kernel
  refine ⟨chosen,fun e he => of_decide_eq_true (List.all_eq_true.mp hits e he),?_⟩
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples
