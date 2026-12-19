import ResidualConditionalPartitionTransversalProjection

namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL

def OnBoundary (s : Switch) (ks : Keys) (a w : Assignment) : Prop :=
  (∀ u ∈ ks,w u = a u) ∧ (∀ u ∉ names s,w u = a u)

def FreeProjection (s : Switch) (ks : Keys) : Prop :=
  ∀ (b : Bool) (a : Assignment), a s.1 = b →
    ∃! w : Assignment, InPhase s b w ∧ OnBoundary s ks a w

theorem unique_lift {s : Switch} {ks : Keys} (ok : Valid s ks) : FreeProjection s ks := by
  intro b a pin
  let w := SignedPropagationSubstitution.restore (substAt s ks b) a
  refine ⟨w,⟨lift_phase ok b pin,⟨fun u h => restore_keys ok b a h,
    fun u h => restore_open ok.1 b a h⟩⟩,?_⟩
  rintro y ⟨phase,edge⟩
  rw [← restore_is_identity phase ok.1]
  funext v
  have agree : y (chosen s ks b v) = a (chosen s ks b v) := by
    by_cases on : v ∈ names s
    · exact edge.1 _ (chosen_image ok b on)
    · rw [chosen_outside ok.1 b on]
      exact edge.2 _ on
  simp [SignedPropagationSubstitution.restore,substAt,w,agree]

private theorem named_not_guard {s : Switch} {u : Nat} (h : u ∈ names s) : u ≠ s.1 := by
  simpa using (List.mem_filter.mp h).2

theorem free_projection_iff {s : Switch} {ks : Keys} (keep : ks ⊆ names s) :
    FreeProjection s ks ↔ Valid s ks := by
  refine ⟨fun free => ⟨keep,?_,?_⟩,unique_lift⟩
  · intro b u used
    by_contra missing
    let p := atPhase s b
    let a := base p
    let other := point p (fun t => t == tagAt s b u)
    have og : a s.1 = b := phase_guard (baseline_member s b)
    obtain ⟨out,_,unique⟩ := free b a og
    have unchanged {v : Nat} (misses : tagAt s b v ≠ tagAt s b u) : other v = a v := by
      have empty : (tagAt s b v == tagAt s b u) = false := beq_false_of_ne misses
      simpa [other,a,p,point,shift,tagAt] using
        show (base p v ^^ (moving p v && (tagAt s b v == tagAt s b u))) = base p v by
          rw [empty]; simp
    have edge : OnBoundary s ks a other := by
      constructor
      · intro v present
        exact unchanged (fun tie => missing ⟨v,present,tie⟩)
      · intro v exterior
        by_cases guard : v = s.1
        · subst v
          exact (phase_guard (s := s) (b := b) ⟨_,rfl⟩).trans og.symm
        · have vu : v ≠ u := fun r => exterior (r.symm ▸ used)
          exact unchanged (fun tie => exterior
            (tied_different_are_listed guard (named_not_guard used) vu tie).1)
    have original := unique a ⟨baseline_member s b,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
    have changed := unique other ⟨⟨_,rfl⟩,edge⟩
    have sameAt := congrFun (changed.trans original.symm) u
    have moveU : moving p u = true := by simp [p,moving,atPhase,named_not_guard used]
    change (a u ^^ (moving p u && (tagAt s b u == tagAt s b u))) = a u at sameAt
    rw [moveU,beq_self_eq_true,Bool.and_self] at sameAt
    cases h : a u <;> simp [h] at sameAt
  · intro b u v hu hv tied
    by_contra apart
    let p := atPhase s b
    let a := Function.update (base p) u (!(base p u))
    have ug := named_not_guard (keep hu)
    have vg := named_not_guard (keep hv)
    have pin : a s.1 = b :=
      (Function.update_of_ne ug.symm _ _).trans (phase_guard (baseline_member s b))
    obtain ⟨w,⟨live,agree⟩,_⟩ := free b a pin
    have relation := ((phase_exact ..).mp live).2 u v ug vg tied
    rw [agree.1 u hu,agree.1 v hv] at relation
    have l : a u = !(base p u) := by simp [a]
    have r : a v = base p v := Function.update_of_ne (Ne.symm apart) _ _
    rw [l,r] at relation
    cases h : base p u <;> cases k : base p v <;> simp [p] at relation

end CanonicalResidual.ConditionalPartitionParity.Transversal
