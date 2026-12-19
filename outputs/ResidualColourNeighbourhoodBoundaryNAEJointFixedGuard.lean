import ResidualColourNeighbourhoodBoundaryNAEJointFixed

namespace CanonicalResidual.NAE.LowOccurrence.JointFixed

open Cslib.Logic.PL
open RetainedBoundary.EdgeQuotient

set_option maxRecDepth 17500
set_option maxHeartbeats 1950000

theorem clean_unique {r : Row} (shape : (r.map Prod.fst).Nodup) : clean r = [r] := by
  have no : tautology r ≠ true := by
    intro bad
    obtain ⟨l,used,both⟩ := List.any_eq_true.mp bad
    have other : opposite l ∈ r := List.contains_iff_mem.mp both
    have impossible : l = opposite l := List.inj_on_of_nodup_map shape used other rfl
    have eq := congrArg Prod.snd impossible
    cases bit : l.2 <;> simp [opposite,bit] at eq
  rw [clean,ite_eq_right no,List.dedup_eq_self.mpr (List.Nodup.of_map _ shape)]

theorem normalize_unique {f : Formula} (shape : DistinctNames f) : normalize f = f := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    change clean r ++ normalize rest = r::rest
    rw [clean_unique (shape r List.mem_cons_self),ih (fun q used => shape q (List.mem_cons_of_mem _ used))]
    rfl

private theorem tail_member {r : Row} {v x : Nat} :
    x ∈ (tailAt v r).map Prod.fst ↔ x ∈ r.map Prod.fst ∧ x ≠ v := by
  constructor
  · rintro used
    obtain ⟨l,there,rfl⟩ := List.mem_map.mp used
    obtain ⟨inRow,diff⟩ := List.mem_filter.mp there
    exact ⟨List.mem_map_of_mem inRow,bne_iff_ne.mp diff⟩
  · rintro ⟨used,diff⟩
    obtain ⟨l,inRow,rfl⟩ := List.mem_map.mp used
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨inRow,bne_iff_ne.mpr diff⟩)

private theorem tail_nonempty {r : Row} {v : Nat} (shape : (r.map Prod.fst).Nodup)
    (hit : carries v r = true) (wide : 2 ≤ r.length) : tailAt v r ≠ [] := by
  intro empty
  obtain ⟨p,inRow,atV⟩ := carries_exact.mp hit
  have only : List.Subset r [p] := by
    intro l used
    have same : l.1 = v := by
      by_contra different
      have inTail : l ∈ tailAt v r := List.mem_filter.mpr ⟨used,bne_iff_ne.mpr different⟩
      exact List.not_mem_nil (empty ▸ inTail)
    exact List.mem_singleton.mpr (List.inj_on_of_nodup_map shape used inRow (same.trans atV.symm))
  have size := (List.Nodup.of_map Prod.fst shape).length_le_of_subset only
  simp only [List.length_singleton] at size
  omega

private theorem fused_names_exact (v : Nat) (r s : Row) :
    (fused v r s).map Prod.fst =
      (tailAt v r).map Prod.fst ++ (tailAt v s).map Prod.fst := by
  unfold fused
  rw [List.map_append]
  split
  · simp [List.map_map,Function.comp_def,opposite]
  · rfl

def Separated (v : Nat) (r s : Row) : Prop :=
  ∀ x ∈ r.map Prod.fst, x ∈ s.map Prod.fst → x = v

private theorem clean_fused_of_separated {v : Nat} {r s : Row} (main : Separated v r s)
    (first : (r.map Prod.fst).Nodup) (second : (s.map Prod.fst).Nodup) :
    clean (fused v r s) = [fused v r s] := by
  apply clean_unique
  rw [fused_names_exact]
  refine List.nodup_append.mpr ⟨(tail_names_sub v r).nodup first,(tail_names_sub v s).nodup second,?_⟩
  intro x used y seen eq
  subst y
  have hr := tail_member.mp used
  have hs := tail_member.mp seen
  exact hr.2 (main x hr.1 hs.1)
where
  tail_names_sub (v : Nat) (r : Row) :
      ((tailAt v r).map Prod.fst).Sublist (r.map Prod.fst) :=
    List.filter_sublist.map Prod.fst

theorem separated_triple_grows {v : Nat} {r s t : Row}
    (nr : (r.map Prod.fst).Nodup) (ns : (s.map Prod.fst).Nodup) (nt : (t.map Prod.fst).Nodup)
    (rs : Separated v r s) (rt : Separated v r t) (st : Separated v s t)
    (hit : carries v r = true) (wide : 2 ≤ r.length) :
    ∃ x, (pairFusions v [r,s,t]).vars.count x = 2 ∧ (CNF.vars ([r,s,t] : Formula)).count x = 1 := by
  obtain ⟨l,inTail⟩ := List.exists_mem_of_ne_nil _ (tail_nonempty nr hit wide)
  let x := l.1
  have tailR : x ∈ (tailAt v r).map Prod.fst := List.mem_map_of_mem inTail
  have inR := (tail_member.mp tailR).1
  have away := (tail_member.mp tailR).2
  have offS : x ∉ s.map Prod.fst := fun yes => away (rs x inR yes)
  have offT : x ∉ t.map Prod.fst := fun yes => away (rt x inR yes)
  have offTailS : x ∉ (tailAt v s).map Prod.fst := fun yes => offS (tail_member.mp yes).1
  have offTailT : x ∉ (tailAt v t).map Prod.fst := fun yes => offT (tail_member.mp yes).1
  have oneR := (List.nodup_iff_count_eq_one.mp nr) x inR
  have uniqueTail : ((tailAt v r).map Prod.fst).Nodup := (List.filter_sublist.map Prod.fst).nodup nr
  have oneTail := (List.nodup_iff_count_eq_one.mp uniqueTail) x tailR
  have pieces : pairFusions v [r,s,t] = [fused v r s,fused v r t,fused v s t] := by
    simp [pairFusions,clean_fused_of_separated rs nr ns,clean_fused_of_separated rt nr nt,
      clean_fused_of_separated st ns nt]
  refine ⟨x,?_,?_⟩
  · rw [pieces]
    simp only [vars_cons,vars_nil,List.append_nil,fused_names_exact,List.count_append,oneTail,
      List.count_eq_zero_of_not_mem offTailS,List.count_eq_zero_of_not_mem offTailT]
  · simp only [vars_cons,vars_nil,List.append_nil,List.count_append,oneR,
      List.count_eq_zero_of_not_mem offS,List.count_eq_zero_of_not_mem offT]

theorem separated_triple_refused {v : Nat} {r s t : Row}
    (nr : (r.map Prod.fst).Nodup) (ns : (s.map Prod.fst).Nodup) (nt : (t.map Prod.fst).Nodup)
    (rs : Separated v r s) (rt : Separated v r t) (st : Separated v s t)
    (hit : carries v r = true) (wide : 2 ≤ r.length) :
    GuardedPairs.summarize [r,s,t] v = none := by
  obtain ⟨x,new,old⟩ := separated_triple_grows nr ns nt rs rt st hit wide
  have reject : GuardedPairs.withinOccurrences [r,s,t] (pairFusions v [r,s,t]) ≠ true := by
    intro accepted
    have count := List.subperm_iff_count.mp (GuardedPairs.within_iff.mp accepted) x
    omega
  change (if GuardedPairs.withinOccurrences [r,s,t] (pairFusions v [r,s,t]) then _ else _) = none
  rw [ite_eq_right reject]

private theorem patch_tails_separated {x : Nat} {k : Fin 9} {r s : Row}
    (hr : r ∈ hitRows (patch x) (atSite x k)) (hs : s ∈ hitRows (patch x) (atSite x k))
    (distinct : r ≠ s) : Separated (atSite x k) r s := by
  intro v vr vs
  have hr' := mem_hitRows.mp hr
  have hs' := mem_hitRows.mp hs
  have cr := List.contains_iff_mem.mp hr'.2
  have cs := List.contains_iff_mem.mp hs'.2
  by_contra diff
  exact patch_line hr'.1 hs'.1 distinct cr vr (Ne.symm diff) cs vs

private theorem private_guard_refused {f : Formula} {x : Nat} {k : Fin 9}
    (old : x ∈ f.distinctVars) (inside : k.val ≠ 0) :
    GuardedPairs.summarize (hitRows (padded f) (atSite x k)) (atSite x k) = none := by
  let v := atSite x k
  rw [private_hit old inside]
  have count := patch_hit_length x k
  generalize eq : hitRows (patch x) v = incident at count ⊢
  rcases incident with _ | ⟨r,_ | ⟨s,_ | ⟨t,_ | ⟨u,us⟩⟩⟩⟩
  · simp at count
  · simp at count
  · simp at count
  · have kr : r ∈ hitRows (patch x) v := eq.symm ▸ List.mem_cons_self
    have ks : s ∈ hitRows (patch x) v := eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
    have kt : t ∈ hitRows (patch x) v := eq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have uniq : [r,s,t].Nodup := eq ▸ patch_hit_nodup x k
    have diff : r ≠ s ∧ r ≠ t ∧ s ≠ t := by simpa [and_assoc] using uniq
    have width := relabel_ternary (atSite x) (indices_left x) pattern_exact_three
    have rShape := width r (mem_hitRows.mp kr).1
    have sShape := width s (mem_hitRows.mp ks).1
    have tShape := width t (mem_hitRows.mp kt).1
    exact separated_triple_refused rShape.2 sShape.2 tShape.2
      (patch_tails_separated kr ks diff.1) (patch_tails_separated kr kt diff.2.1)
      (patch_tails_separated ks kt diff.2.2) (mem_hitRows.mp kr).2 (by rw [rShape.1]; decide)
  · simp at count

theorem padded_guard_refused {f : Formula} {v : Nat} (used : v ∈ (padded f).vars) :
    GuardedPairs.offer (padded f) v = none := by
  obtain ⟨x,old,k,rfl⟩ := padded_name_site used
  unfold GuardedPairs.offer
  by_cases anchor : k.val = 0
  · have same : atSite x k = home x := by simp [home,anchor]
    rw [same]
    have count := old_hit_more_than_three old
    generalize part : hitRows (padded f) (home x) = incident at count ⊢
    rcases incident with _ | ⟨r,_ | ⟨s,_ | ⟨t,_ | ⟨u,us⟩⟩⟩⟩
    · simp at count
    · simp at count
    · simp at count
    · simp at count
    · rfl
  · rw [private_guard_refused old anchor]
    rfl

theorem padded_guard_fixed {f : Formula} (width : f.IsExactThreeDistinct) :
    GuardedPairs.close (padded f) = padded f := by
  have located : GuardedPairs.locate (padded f) = none :=
    List.findSome?_eq_none_iff.mpr (fun v live => padded_guard_refused (CNF.mem_distinctVars.mp live))
  have step : GuardedPairs.step (padded f) = padded f := by simp [GuardedPairs.step,located]
  have norm : normalize (padded f) = padded f :=
    normalize_unique (fun r used => (padded_exact_three width r used).2)
  rw [GuardedPairs.close,norm,GuardedPairs.rounds,Function.iterate_fixed step]

theorem padded_local_fixed (f : Formula) :
    LocalClosure.run (padded f) = (padded f,[]) := by
  have no : LocalClosure.locate (padded f) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro v used
    apply List.findSome?_eq_none_iff.mpr
    intro w _
    by_cases lt : v < w
    · have different := padded_no_twins (CNF.mem_distinctVars.mp used) (Nat.ne_of_lt lt)
      simp [LocalClosure.tryPair,lt,different]
    · simp [LocalClosure.tryPair,lt]
  have step : LocalClosure.tick (padded f,[]) = (padded f,[]) := by
    simp [LocalClosure.tick,no]
  rw [LocalClosure.run,LocalClosure.rounds,Function.iterate_fixed step]

#print axioms separated_triple_grows
#print axioms padded_guard_fixed
#print axioms padded_local_fixed

end CanonicalResidual.NAE.LowOccurrence.JointFixed

