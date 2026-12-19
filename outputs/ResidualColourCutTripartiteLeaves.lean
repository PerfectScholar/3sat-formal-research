import ResidualColourCutFactorCompleteness
import ResidualColourCutTripartiteBarrier

namespace CanonicalResidual.ColourApexFold.CutFactor.JoinedTripartite

private theorem third_name {xs : List Nat} (nd : xs.Nodup) (large : 3 ≤ xs.length) (a b : Nat) :
    ∃ c ∈ xs,c ≠ a ∧ c ≠ b := by
  by_contra noThird
  have covers : xs.toFinset ⊆ ({a,b} : Finset Nat) := by
    intro c used
    by_cases ca : c = a
    · simp [ca]
    by_cases cb : c = b
    · simp [cb]
    exact (noThird ⟨c,List.mem_toFinset.mp used,ca,cb⟩).elim
  have pair : ({a,b} : Finset Nat).card ≤ 2 := by
    by_cases same : a = b
    · subst b
      simp
    · rw [Finset.card_pair same]
  have count := (Finset.card_le_card covers).trans pair
  rw [List.toFinset_card_of_nodup nd] at count
  omega

private theorem port_separates_arms {xs : List Nat} {p u v : Nat} {i : Fin 3}
    (subset : xs ⊆ joined.1) (port : p ∈ xs) (root : 0 ∈ xs → p = 0)
    (hu : u ∈ xs) (hv : v ∈ xs) (offU : u ≠ p) (offV : v ≠ p)
    (inside : u ∈ arm i) (outside : v ∉ arm i) :
    ∃ cut,Valid (induce joined xs) cut := by
  let selected := xs.filter fun x => ((arm i).contains x && x != p)
  have mem (x : Nat) : x ∈ selected ↔ x ∈ xs ∧ x ∈ arm i ∧ x ≠ p := by
    simp only [selected,List.mem_filter,Bool.and_eq_true_iff,List.contains_iff_mem,bne_iff_ne]
  refine ⟨(p,selected),⟨List.ne_nil_of_mem ((mem u).mpr ⟨hu,inside,offU⟩),
    fun x h => ((mem x).mp h).1,?_ ,?_⟩,v,hv,offV,fun h => outside ((mem v).mp h).2.1⟩
  · intro x eq
    have same := (Option.some.inj eq).symm
    subst x
    exact ⟨port,fun h => ((mem p).mp h).2.2 rfl⟩
  · intro x hx y hy edge
    obtain ⟨xLive,xArm,_⟩ := (mem x).mp hx
    have source := (induced_adjacent (g := joined) xLive hy).symm.trans edge
    rcases (arm_closed i).closed x xArm y (subset hy) source with atRoot | yArm
    · have atZero := (Option.some.inj atRoot).symm
      subst y
      exact .inl (congrArg some (root hy))
    · by_cases atPort : y = p
      · exact .inl (congrArg some atPort.symm)
      · exact .inr ((mem y).mpr ⟨hy,yArm,atPort⟩)

private theorem one_arm_for_nonroot {xs : List Nat} (subset : xs ⊆ joined.1) (distinct : xs.Nodup)
    (large : 3 ≤ xs.length) (stable : ∀ cut,¬ Valid (induce joined xs) cut)
    {u : Nat} (hu : u ∈ xs) {i : Fin 3} (inside : u ∈ arm i) :
    ∀ v ∈ xs,v ≠ 0 → v ∈ arm i := by
  intro v hv nonroot
  by_contra noArm
  by_cases atRoot : 0 ∈ xs
  · obtain ⟨cut,valid⟩ := port_separates_arms subset atRoot (fun _ => rfl)
      hu hv (fun eq => root_outside i (eq ▸ inside)) nonroot inside noArm
    exact stable cut valid
  · obtain ⟨p,live,a,b⟩ := third_name distinct large u v
    obtain ⟨cut,valid⟩ := port_separates_arms subset live (fun h => (atRoot h).elim)
      hu hv a.symm b.symm inside noArm
    exact stable cut valid

private theorem root_only_to_hook {v : Nat} (edge : adjacent joined 0 v = true) :
    ∃ i : Fin 3,v = vertex i 0 := by
  rcases adjacent_iff.mp edge with forward | backward
  · rcases edge_view forward with ⟨i,_,h⟩ | ⟨i,a,b,_,h,_⟩
    · exact ⟨i,h⟩
    · unfold vertex at h
      omega
  · rcases edge_view backward with ⟨i,_,h⟩ | ⟨i,a,b,_,_,h⟩ <;> unfold vertex at h <;> omega

theorem stable_leaf_single_arm {xs : List Nat} (subset : xs ⊆ joined.1) (distinct : xs.Nodup)
    (large : 3 ≤ xs.length) (stable : ∀ cut,¬ Valid (induce joined xs) cut) :
    ∃ i : Fin 3,xs ⊆ arm i := by
  obtain ⟨u,hu,notZero,_⟩ := third_name distinct large 0 0
  obtain ⟨i,k,hk,rfl⟩ := vertex_view (subset hu) notZero
  have oneArm := one_arm_for_nonroot subset distinct large stable hu (arm_offset i hk)
  have offRoot : 0 ∉ xs := by
    intro root
    have adjacentHook {v : Nat} (live : v ∈ xs) (edge : adjacent joined 0 v = true) : v = vertex i 0 := by
      obtain ⟨j,rfl⟩ := root_only_to_hook edge
      have nonzero : vertex j 0 ≠ 0 := by unfold vertex; omega
      have same := unique_arm (oneArm _ live nonzero) (arm_offset j (by decide : 0 < 8))
      rw [same]
    have usePort (p v : Nat) (hp : p ∈ xs) (pOff : p ≠ 0) (hv : v ∈ xs) (vOff : v ≠ 0) (away : v ≠ p)
        (contact : ∀ y ∈ xs,adjacent joined 0 y = true → y = p) : False := by
      have valid : Valid (induce joined xs) (p,[0]) := by
        refine ⟨⟨by simp,?_,?_,?_⟩,v,hv,away,by simpa using vOff⟩
        · intro x member
          have label := List.mem_singleton.mp member
          change x ∈ xs
          simpa only [label] using root
        · intro x eq
          have same := (Option.some.inj eq).symm
          subst x
          exact ⟨hp,by simpa using pOff⟩
        · intro x mem y yLive edge
          have label := List.mem_singleton.mp mem
          subst x
          have original := (induced_adjacent (g := joined) root yLive).symm.trans edge
          exact .inl (congrArg some (contact y yLive original).symm)
      exact stable (p,[0]) valid
    by_cases hook : vertex i 0 ∈ xs
    · obtain ⟨v,hv,a,b⟩ := third_name distinct large 0 (vertex i 0)
      exact usePort (vertex i 0) v hook (by unfold vertex; omega) hv a b
        (fun _ h edge => adjacentHook h edge)
    · obtain ⟨p,hp,a,b⟩ := third_name distinct large 0 (vertex i k)
      exact usePort p (vertex i k) hp a hu notZero b.symm (fun y hy edge => by
        have eq := adjacentHook hy edge
        exact (hook (eq ▸ hy)).elim)
  exact ⟨i,fun v hv => oneArm v hv (fun same => offRoot (same ▸ hv))⟩

end CanonicalResidual.ColourApexFold.CutFactor.JoinedTripartite
