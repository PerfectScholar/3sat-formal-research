import ResidualGuardSupportFolding

namespace CanonicalResidual.GuardSupport.Folding

open Packing (Within)

def closeFrom (left right : α) : List α → List (List α)
  | [] => [[left,right]]
  | x :: tail => [left,x] :: closeFrom x right tail

def cycle : List α → List (List α)
  | [] => []
  | x :: tail => closeFrom x x tail

private theorem closeFrom_scope {m x y : α} {xs : List α} {r : List α}
    (used : r ∈ closeFrom x y xs) (named : m ∈ r) : m = x ∨ m = y ∨ m ∈ xs := by
  induction xs generalizing x with
  | nil =>
    have eq := List.mem_singleton.mp used
    subst r
    simpa using named
  | cons head tail ih =>
    rcases List.mem_cons.mp used with eq | rest
    · subst r
      rcases List.mem_cons.mp named with hx | hh
      · exact .inl hx
      · exact .inr (.inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp hh))))
    · rcases ih rest with h | h | h
      · exact .inr (.inr (List.mem_cons.mpr (.inl h)))
      · exact .inr (.inl h)
      · exact .inr (.inr (List.mem_cons_of_mem _ h))

private theorem closeFrom_map (h : α → β) (x y : α) (xs : List α) :
    (closeFrom x y xs).map (List.map h) = closeFrom (h x) (h y) (xs.map h) := by
  induction xs generalizing x with
  | nil => rfl
  | cons first rest ih => simp [closeFrom,ih]

theorem cycle_shrinks {α : Type} [DecidableEq α] (a b c : α) (rest : List α)
    (distinct : (a :: b :: c :: rest).Nodup) :
    Valid (cycle (a :: b :: c :: rest)) (b,a,c) ∧
    fold (cycle (a :: b :: c :: rest)) (b,a,c) = cycle (a :: rest) := by
  have unpack := List.nodup_cons.mp distinct
  have notA := unpack.1
  have notB := (List.nodup_cons.mp unpack.2).1
  have notC := (List.nodup_cons.mp (List.nodup_cons.mp unpack.2).2).1
  have ba : b ≠ a := fun h => notA (List.mem_cons.mpr (.inl h.symm))
  have bc : b ≠ c := fun h => notB (List.mem_cons.mpr (.inl h))
  have ac : a ≠ c := fun h => notA (by simp [h])
  have noCenter (r : List α) (inside : r ∈ closeFrom c a rest) : b ∉ r := by
    intro on
    rcases closeFrom_scope inside on with eq | eq | tail
    · exact bc eq
    · exact ba eq
    · exact notB (List.mem_cons_of_mem _ tail)
  have unfolded : cycle (a :: b :: c :: rest) = [a,b] :: [b,c] :: closeFrom c a rest := rfl
  constructor
  · refine ⟨ba,bc,ac,?_,?_,?_⟩
    · exact ⟨[a,b], by rw [unfolded]; simp, pairRow_exact.mpr ⟨by simp,by simp,by simp⟩⟩
    · exact ⟨[b,c], by rw [unfolded]; simp, pairRow_exact.mpr ⟨by simp,by simp,by simp⟩⟩
    · intro r included on
      rw [unfolded] at included
      rcases List.mem_cons.mp included with rfl | tail
      · exact .inl (by simp)
      · rcases List.mem_cons.mp tail with rfl | ext
        · exact .inr (by simp)
        · exact (noCenter _ ext on).elim
  · have filtered : outside (cycle (a :: b :: c :: rest)) b = closeFrom c a rest := by
      rw [unfolded]
      simp [outside]
      exact noCenter
    have unchanged : rest.map (identify (b,a,c)) = rest := by
      conv_rhs => rw [← List.map_id rest]
      apply List.map_congr_left
      intro p used
      have pc : p ≠ c := fun eq => notC (eq ▸ used)
      simp [identify, pc]
    unfold fold
    rw [filtered,closeFrom_map,unchanged]
    simp [cycle,identify,ac]

private theorem one_common {α : Type} [DecidableEq α] {f : List (List α)} {a : α}
    (nonempty : f ≠ []) (every : ∀ r ∈ f, a ∈ r) (k : Nat) : Within f k ↔ 1 ≤ k := by
  constructor
  · rintro ⟨s, h, bound⟩
    obtain ⟨r, used⟩ := List.exists_mem_of_ne_nil f nonempty
    obtain ⟨p, _, chosen⟩ := h r used
    exact (Finset.card_pos.mpr ⟨p,chosen⟩).trans_le bound
  · intro room
    exact ⟨{a}, fun r h => ⟨a, every r h, Finset.mem_singleton_self a⟩, by simpa using room⟩

theorem cycle_budget {α : Type} [DecidableEq α] (vs : List α) (distinct : vs.Nodup) (k : Nat) :
    Within (cycle vs) k ↔ (vs.length + 1) / 2 ≤ k := by
  match vs with
  | [] => exact ⟨fun _ => by simp, fun _ => ⟨∅,by simp [cycle,Covers],by simp⟩⟩
  | [a] =>
    have count : (([a] : List α).length + 1) / 2 = 1 := by change 2 / 2 = 1; decide
    rw [count]
    exact one_common (f := cycle [a]) (a := a) (by simp [cycle,closeFrom]) (by simp [cycle,closeFrom]) k
  | [a,b] =>
    have count : (([a,b] : List α).length + 1) / 2 = 1 := by change 3 / 2 = 1; decide
    rw [count]
    exact one_common (f := cycle [a,b]) (a := a) (by simp [cycle,closeFrom]) (by simp [cycle,closeFrom]) k
  | a :: b :: c :: rest =>
    obtain ⟨ok, next⟩ := cycle_shrinks a b c rest distinct
    have tail : (a :: rest).Nodup := by
      have h : (a :: rest).Sublist (a :: b :: c :: rest) :=
        List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
      exact distinct.sublist h
    have smaller := cycle_budget (a :: rest) tail (k-1)
    rw [fold_exact ok, next, smaller]
    simp only [List.length_cons]
    omega
termination_by vs.length
decreasing_by simp_wf

end CanonicalResidual.GuardSupport.Folding

#print axioms CanonicalResidual.GuardSupport.Folding.cycle_budget
