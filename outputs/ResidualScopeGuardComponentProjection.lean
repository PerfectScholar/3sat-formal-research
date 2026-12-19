import ResidualScopeExteriorGuardGroupsNative

/-! Project independent exterior components by learning all incompatible subsets of their inside keys. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardComponents

open Cslib.Logic.PL Cslib.Complexity

abbrev Row := Clause Nat × Clause Nat
abbrev Block := List Row

def accepts (b : Block) (x a : Nat → Bool) : Prop :=
  ∀ r ∈ b, r.1.eval x = true ∨ r.2.eval a = true

def keys (b : Block) : CNF Nat := ((b.map Prod.fst).filter (fun k => !k.isEmpty)).dedup

def guards (b : Block) (ks : CNF Nat) : CNF Nat :=
  (b.filter (fun r => r.1.isEmpty || ks.contains r.1)).map Prod.snd

def menu (ks : CNF Nat) : List (CNF Nat) :=
  let first := ks.take 1
  let second := (ks.drop 1).take 1
  [[],first,second,first++second].dedup

def emit (b : Block) (ks : CNF Nat) : CNF Nat :=
  if TwoSAT.solve (guards b ks) then [] else [ks.flatten]

def projection (b : Block) : CNF Nat := (menu (keys b)).flatMap (emit b)

def Eligible (b : Block) : Prop :=
  (keys b).length ≤ 2 ∧ ∀ r ∈ b, r.2.length ≤ 2

theorem keys_iff {b : Block} {k : Clause Nat} : k ∈ keys b ↔ k ≠ [] ∧ ∃ r ∈ b, r.1 = k := by
  simp only [keys,List.mem_dedup,List.mem_filter,List.mem_map]
  rw [and_comm]
  simp

private theorem menu_count (ks : CNF Nat) : (menu ks).length ≤ 4 :=
  (List.dedup_sublist _).length_le

private theorem menu_subset {ks bs : CNF Nat} (h : bs ∈ menu ks) : bs ⊆ ks := by
  have used := List.mem_dedup.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  have first : ks.take 1 ⊆ ks := (List.take_sublist ..).subset
  have second : (ks.drop 1).take 1 ⊆ ks := fun _ h =>
    (List.drop_sublist ..).subset ((List.take_sublist ..).subset h)
  rcases used with rfl | rfl | rfl | rfl
  · simp
  · exact first
  · exact second
  · intro k seen
    exact (List.mem_append.mp seen).elim (fun h => first h) (fun h => second h)

private theorem menu_filter {ks : CNF Nat} (small : ks.length ≤ 2) (p : Clause Nat → Bool) :
    ks.filter p ∈ menu ks := by
  apply List.mem_dedup.mpr
  cases ks with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => cases ha : p a <;> simp [ha]
    | cons b tail =>
      have empty : tail = [] := by cases tail <;> simp_all
      subst tail
      cases ha : p a <;> cases hb : p b <;> simp [ha,hb]

private theorem menu_width {ks bs : CNF Nat} (h : bs ∈ menu ks) : bs.length ≤ 2 := by
  have used := List.mem_dedup.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  have first : (ks.take 1).length ≤ 1 := by simp
  have second : ((ks.drop 1).take 1).length ≤ 1 := by simp
  rcases used with rfl | rfl | rfl | rfl
  · simp
  · omega
  · omega
  · rw [List.length_append]; omega

private theorem guards_narrow {b : Block} (short : ∀ r ∈ b, r.2.length ≤ 2) (ks : CNF Nat) :
    ∀ c ∈ guards b ks, (c : Clause Nat).length ≤ 2 := by
  intro c found
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp found
  exact short r (List.mem_filter.mp used).1

private theorem flattened_true (ks : CNF Nat) (x : Nat → Bool) :
    Clause.eval x ks.flatten = true ↔ ∃ k ∈ ks, (k : Clause Nat).eval x = true := by
  constructor
  · intro yes
    obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨k,seen,occurs⟩ := List.mem_flatten.mp used
    exact ⟨k,seen,(Clause.eval_eq_true_iff ..).mpr ⟨l,occurs,hit⟩⟩
  · rintro ⟨k,seen,yes⟩
    obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_flatten.mpr ⟨k,seen,used⟩,hit⟩

private theorem guard_of_model {b : Block} {ks : CNF Nat} {x a : Nat → Bool}
    (yes : accepts b x a) (every : ∀ k ∈ ks, (k : Clause Nat).eval x = false) : (guards b ks).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨valid,marked⟩ := List.mem_filter.mp hr
  have justification : r.1.isEmpty = true ∨ r.1 ∈ ks := by simpa using marked
  have no : r.1.eval x = false := by
    rcases justification with nil | forced
    · rw [List.isEmpty_iff.mp nil]
      rfl
    · exact every _ forced
  exact (yes r valid).resolve_left (by simp [no])

theorem projection_sound {b : Block} (short : ∀ r ∈ b, r.2.length ≤ 2) {x a : Nat → Bool}
    (yes : accepts b x a) : (projection b).eval x = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨ks,_,printed⟩ := List.mem_flatMap.mp used
  unfold emit at printed
  split at printed
  · exact False.elim (List.not_mem_nil printed)
  · rename_i no
    obtain rfl := List.mem_singleton.mp printed
    apply Bool.eq_true_of_not_eq_false
    intro all
    have none : ∀ k ∈ ks, (k : Clause Nat).eval x = false := by
      intro k used
      apply Bool.eq_false_of_not_eq_true
      intro sat
      have hit := (flattened_true ks x).mpr ⟨k,used,sat⟩
      rw [all] at hit
      contradiction
    exact no ((TwoSAT.solve_eq_true_iff_mem _).mpr ⟨guards_narrow short ks,a,guard_of_model yes none⟩)

theorem projection_exact {b : Block} (ready : Eligible b) (x : Nat → Bool) :
    (projection b).eval x = true ↔ ∃ a, accepts b x a := by
  constructor
  · intro model
    let ks := (keys b).filter (fun k => !(k.eval x))
    have candidate : ks ∈ menu (keys b) := menu_filter ready.1 _
    have isSat : TwoSAT.solve (guards b ks) = true := by
      by_contra no
      have generated : ks.flatten ∈ projection b := List.mem_flatMap.mpr
        ⟨ks,candidate,by simp [emit,no]⟩
      obtain ⟨k,used,yes⟩ := (flattened_true ks x).mp ((CNF.eval_eq_true_iff ..).mp model _ generated)
      have lies := (List.mem_filter.mp used).2
      simp [yes] at lies
    obtain ⟨a,yes⟩ := (TwoSAT.solve_eq_true_iff_mem _).mp isSat |>.2
    refine ⟨a,fun r used => ?_⟩
    by_cases innerYes : r.1.eval x = true
    · exact Or.inl innerYes
    · apply Or.inr
      have select : r.1.isEmpty = true ∨ r.1 ∈ ks := by
        by_cases nil : r.1 = []
        · simp [nil]
        · have key := keys_iff.mpr ⟨nil,r,used,rfl⟩
          exact Or.inr (List.mem_filter.mpr ⟨key,by simp [innerYes]⟩)
      have accepted : r.2 ∈ guards b ks := List.mem_map.mpr
        ⟨r,List.mem_filter.mpr ⟨used,by simpa using select⟩,rfl⟩
      exact (CNF.eval_eq_true_iff ..).mp yes r.2 accepted
  · rintro ⟨a,sat⟩
    exact projection_sound ready.2 sat

theorem projection_count (b : Block) : (projection b).length ≤ 4 := by
  have count (opts : List (CNF Nat)) : (opts.flatMap (emit b)).length ≤ opts.length := by
    induction opts with
    | nil => simp
    | cons ks rest ih =>
      have one : (emit b ks).length ≤ 1 := by unfold emit; split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact (count _).trans (menu_count _)

theorem projection_binary {b : Block} (one : ∀ k ∈ keys b, (k : Clause Nat).length ≤ 1) :
    ∀ c ∈ projection b, (c : Clause Nat).length ≤ 2 := by
  intro c used
  obtain ⟨ks,hks,seen⟩ := List.mem_flatMap.mp used
  unfold emit at seen
  split at seen
  · exact (List.not_mem_nil seen).elim
  · obtain rfl := List.mem_singleton.mp seen
    have bound (ls : CNF Nat) (sub : ls ⊆ keys b) : ls.flatten.length ≤ ls.length := by
      induction ls with
      | nil => simp
      | cons k rest ih =>
        simp only [List.flatten_cons,List.length_append,List.length_cons]
        have head := one k (sub List.mem_cons_self)
        have tail := ih (fun x hx => sub (List.mem_cons_of_mem _ hx))
        omega
    exact (bound ks (menu_subset hks)).trans (menu_width hks)

end CanonicalResidual.PinSummary.ExteriorScope.GuardComponents
