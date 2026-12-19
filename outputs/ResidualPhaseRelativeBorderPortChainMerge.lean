import ResidualPhaseRelativeBorderPortChainProblem

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain

open NeutralCycle (Gate)

def tagPrivate (i : Nat) (g : Gate) : Gate :=
  (Nat.pair i g.1, Nat.pair i g.2.1, g.2.2)

def mergeFrom (i : Nat) (parts : Network) : List Gate :=
  (parts.zipIdx i).flatMap fun p => p.1.map (tagPrivate p.2)

def merge (parts : Network) : List Gate := mergeFrom 0 parts

private theorem mergeFrom_cons (i : Nat) (gs : List Gate) (parts : Network) :
    mergeFrom i (gs :: parts) = gs.map (tagPrivate i) ++ mergeFrom (i+1) parts := rfl

theorem merge_exact (a : Nat → Bool) (parts : Network) :
    region a (merge parts) ↔ ∀ gs ∈ parts, region a gs := by
  change (∃ b : Nat → Bool, ∀ g ∈ (parts.zipIdx).flatMap (fun p => p.1.map (tagPrivate p.2)),
    holds a b g) ↔ _
  constructor
  · rintro ⟨b,hb⟩ gs used
    obtain ⟨i,hi⟩ := List.getElem?_of_mem used
    refine ⟨fun x => b (Nat.pair i x), fun g hg => ?_⟩
    exact hb (tagPrivate i g) (List.mem_flatMap.mpr
      ⟨(gs,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,List.mem_map_of_mem hg⟩)
  · intro accepted
    have when (i : Nat) : region a (parts[i]?.getD []) := by
      cases ei : parts[i]? with
      | none => exact ⟨fun _ => false, by simp⟩
      | some gs => exact accepted gs (List.fst_mem_of_mem_zipIdx
          (List.mk_mem_zipIdx_iff_getElem?.mpr ei))
    choose model valid using when
    refine ⟨fun x => model (Nat.unpair x).1 (Nat.unpair x).2, fun g hg => ?_⟩
    obtain ⟨⟨gs,i⟩,listed,hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨gate,present,rfl⟩ := List.mem_map.mp hg
    have h := valid i gate (by simpa [List.mk_mem_zipIdx_iff_getElem?.mp listed] using present)
    simpa only [holds,tagPrivate,Prod.fst,Prod.snd,Nat.unpair_pair] using h

theorem merge_length_le (parts : Network) (n : Nat)
    (bound : ∀ gs ∈ parts, gs.length≤n) : (merge parts).length≤parts.length*n := by
  change (mergeFrom 0 parts).length≤_
  generalize 0 = i
  induction parts generalizing i with
  | nil => simp [mergeFrom]
  | cons gs tail ih =>
    rw [mergeFrom_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    have sum := Nat.add_le_add (bound gs List.mem_cons_self)
      (ih (fun r hr => bound r (List.mem_cons_of_mem _ hr)) (i+1))
    omega

theorem merge_distinct (parts : Network) (distinct : ∀ gs ∈ parts, ∀g∈gs, g.1≠g.2.1) :
    ∀ g ∈ merge parts, g.1≠g.2.1 := by
  intro g hg
  obtain ⟨⟨gs,i⟩,listed,hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨gate,present,rfl⟩ := List.mem_map.mp hg
  intro eq
  exact distinct gs (List.fst_mem_of_mem_zipIdx listed) gate present (Nat.pair_eq_pair.mp eq).2

private theorem tagPrivate_count (gs : List Gate) (i slot v : Nat) :
    useCount (gs.map (tagPrivate i)) (Nat.pair slot v) =
      if slot=i then useCount gs v else 0 := by
  by_cases h : slot=i
  · subst slot
    simp [useCount,List.filter_map,Function.comp_def,tagPrivate,Nat.pair_eq_pair]
  · simp [useCount,List.filter_map,Function.comp_def,tagPrivate,Nat.pair_eq_pair,h]

private theorem mergeFrom_count_le (parts : Network) (k slot v : Nat)
    (bound : ∀ gs∈parts, ∀x, useCount gs x≤3) :
    useCount (mergeFrom k parts) (Nat.pair slot v) ≤ if slot<k then 0 else 3 := by
  induction parts generalizing k with
  | nil => simp [mergeFrom,useCount]
  | cons gs tail ih =>
    have rest := ih (k+1) (fun r hr => bound r (List.mem_cons_of_mem _ hr))
    have first := bound gs List.mem_cons_self v
    rw [mergeFrom_cons,show ∀ xs ys, useCount (xs++ys) (Nat.pair slot v) =
      useCount xs (Nat.pair slot v)+useCount ys (Nat.pair slot v) by
        intros; simp [useCount,List.filter_append],tagPrivate_count]
    by_cases h : slot=k
    · subst slot
      simp at rest ⊢
      omega
    · simp only [ite_eq_right h,Nat.zero_add]
      by_cases before : slot<k
      · simpa [before,show slot<k+1 by omega] using rest
      · simpa [before,show ¬slot<k+1 by omega] using rest

theorem merge_count_le (parts : Network) (v : Nat)
    (bound : ∀ gs∈parts, ∀x, useCount gs x≤3) : useCount (merge parts) v≤3 := by
  simpa [merge,Nat.pair_unpair] using
    mergeFrom_count_le parts 0 (Nat.unpair v).1 (Nat.unpair v).2 bound

theorem merge_port {parts : Network} {v : Nat} (used : v ∈ freePorts (merge parts)) :
    ∃ gs∈parts, v∈freePorts gs := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
  obtain ⟨hg,live⟩ := List.mem_filter.mp hg
  obtain ⟨⟨gs,i⟩,listed,hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨gate,present,rfl⟩ := List.mem_map.mp hg
  exact ⟨gs,List.fst_mem_of_mem_zipIdx listed,List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨gate,List.mem_filter.mpr ⟨present,live⟩,rfl⟩)⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain
