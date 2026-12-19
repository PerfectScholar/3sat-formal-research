import ResidualConditionalPartitionTransversalDecision

/-! A partial common coordinate set can be completed independently in the
two phases. Each missing block contributes a single old variable name. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 9000
set_option maxHeartbeats 2600000

def Partial (s : Switch) (ks : Keys) : Prop :=
  ks ⊆ names s ∧ Separates s ks

def PhaseKeys (s : Switch) (b : Bool) (ks : Keys) : Prop :=
  ks ⊆ names s ∧ (∀ u ∈ names s,∃ v ∈ ks,tagAt s b v = tagAt s b u) ∧
    ∀ u v,u ∈ ks → v ∈ ks → tagAt s b u = tagAt s b v → u = v

private theorem off_guard {s : Switch} {u : Nat} (h : u ∈ names s) : u ≠ s.1 := by
  simpa using (List.mem_filter.mp h).2

theorem chosen_for_cover {s : Switch} {ks : Keys} {b : Bool} {u : Nat}
    (used : u ∈ names s) (found : ∃ v ∈ ks,tagAt s b v = tagAt s b u) :
    chosen s ks b u ∈ ks := by
  rw [chosen,ite_eq_right (by simp [off_guard used])]
  cases h : locate s ks b u with
  | some w => exact List.mem_of_find?_eq_some h
  | none =>
    obtain ⟨v,present,same⟩ := found
    exact ((List.find?_eq_none.mp h) v present (beq_iff_eq.mpr same)).elim

private theorem full_choice_mem {s : Switch} (b : Bool) {u : Nat} (used : u ∈ names s) :
    chosen s (names s) b u ∈ names s :=
  chosen_for_cover used ⟨u,used,rfl⟩

private theorem full_choice_same {s : Switch} {b : Bool} {u v : Nat}
    (ul : u ∈ names s) (vl : v ∈ names s) (tie : tagAt s b u = tagAt s b v) :
    chosen s (names s) b u = chosen s (names s) b v := by
  have same : locate s (names s) b u = locate s (names s) b v := by
    unfold locate
    rw [tie]
  have notNone : locate s (names s) b u ≠ none := by
    intro absent
    exact ((List.find?_eq_none.mp absent) u ul (by simp)).elim
  rw [chosen,chosen,ite_eq_right (by simp [off_guard ul]),ite_eq_right (by simp [off_guard vl]),← same]
  cases h : locate s (names s) b u
  · exact (notNone h).elim
  · rfl

def omitted (s : Switch) (ks : Keys) (b : Bool) : Keys :=
  (names s).filter fun u => !coverage s ks b u

def finishPhase (s : Switch) (ks : Keys) (b : Bool) : Keys :=
  ks ++ ((omitted s ks b).map (chosen s (names s) b)).dedup

private theorem cover_test {s : Switch} {ks : Keys} {b : Bool} {u : Nat} :
    coverage s ks b u = true ↔ ∃ w ∈ ks,tagAt s b w = tagAt s b u := by
  simp [coverage,List.any_eq_true]

private theorem extra_origin {s : Switch} {ks : Keys} {b : Bool} {v : Nat}
    (h : v ∈ ((omitted s ks b).map (chosen s (names s) b)).dedup) :
    ∃ u ∈ names s, coverage s ks b u = false ∧ chosen s (names s) b u = v := by
  obtain ⟨u,hu,same⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  obtain ⟨used,missing⟩ := List.mem_filter.mp hu
  exact ⟨u,used,by simpa only [Bool.not_eq_true'] using missing,same⟩

theorem finish_preserves (s : Switch) (ks : Keys) (b : Bool) : ks ⊆ finishPhase s ks b :=
  fun _ used => List.mem_append_left _ used

theorem finish_valid {s : Switch} {ks : Keys} (ok : Partial s ks) (b : Bool) :
    PhaseKeys s b (finishPhase s ks b) := by
  refine ⟨?_,?_,?_⟩
  · intro v present
    rcases List.mem_append.mp present with old | extra
    · exact ok.1 old
    · obtain ⟨u,used,_,rfl⟩ := extra_origin extra
      exact full_choice_mem b used
  · intro u used
    cases h : coverage s ks b u with
    | false =>
      have omittedU : u ∈ omitted s ks b := List.mem_filter.mpr ⟨used,by simp [h]⟩
      exact ⟨chosen s (names s) b u, List.mem_append_right _ (List.mem_dedup.mpr
        (List.mem_map_of_mem omittedU)), chosen_ties s (names s) b u⟩
    | true =>
      obtain ⟨w,stored,tag⟩ := cover_test.mp h
      exact ⟨w,finish_preserves s ks b stored,tag⟩
  · intro u v hu hv tie
    have incompatible {x y : Nat} (old : x ∈ ks)
        (extra : y ∈ ((omitted s ks b).map (chosen s (names s) b)).dedup)
        (same : tagAt s b x = tagAt s b y) : False := by
      obtain ⟨w,_,gone,rfl⟩ := extra_origin extra
      have yes := cover_test.mpr ⟨x,old,same.trans (chosen_ties s (names s) b w)⟩
      exact Bool.false_ne_true (gone.symm.trans yes)
    rcases List.mem_append.mp hu with h | h <;> rcases List.mem_append.mp hv with j | j
    · exact ok.2 b u v h j tie
    · exact (incompatible h j tie).elim
    · exact (incompatible j h tie.symm).elim
    · obtain ⟨x,xUsed,_,rfl⟩ := extra_origin h
      obtain ⟨y,yUsed,_,rfl⟩ := extra_origin j
      exact full_choice_same xUsed yUsed
        ((chosen_ties s (names s) b x).symm.trans (tie.trans (chosen_ties s (names s) b y)))

private theorem read_same_bit (x d e k : Bool) :
    ((signedValue x (d ^^ k) ^^ signedValue x (e ^^ k))) = (d ^^ e) := by
  cases x <;> cases d <;> cases e <;> cases k <;> decide

theorem restore_phase {s : Switch} {ks : Keys} {b : Bool} (ok : PhaseKeys s b ks) {a : Assignment}
    (pin : a s.1 = b) : InPhase s b (SignedPropagationSubstitution.restore (substAt s ks b) a) := by
  apply (phase_exact ..).mpr
  refine ⟨(restore_guard s ks b a).trans pin,fun u v ug vg tie => ?_⟩
  by_cases eq : u = v
  · subst v
    cases SignedPropagationSubstitution.restore (substAt s ks b) a u <;> cases base (atPhase s b) u <;> decide
  · obtain ⟨ul,vl⟩ := tied_different_are_listed ug vg eq tie
    have rep := ok.2.2 _ _ (chosen_for_cover ul (ok.2.1 u ul)) (chosen_for_cover vl (ok.2.1 v vl))
      ((chosen_ties s ks b u).trans (tie.trans (chosen_ties s ks b v).symm))
    unfold SignedPropagationSubstitution.restore substAt
    rw [← rep]
    exact read_same_bit ..

theorem phase_image_vars {s : Switch} {ks : Keys} {b : Bool} (ok : PhaseKeys s b ks)
    {f : CNF Nat} {v : Nat} (used : v ∈ (image s ks b f).vars) :
    v ≠ s.1 ∧ (v ∈ ks ∨ (v ∈ f.vars ∧ v ∉ names s)) := by
  obtain ⟨r,hr,t,lit⟩ := CNF.mem_vars.mp used
  have inMapped : r ∈ CanonicalResidual.ProjectionWidth.CommonQuotient.mapped (substAt s ks b)
      (f.restrict s.1 b) := (List.mem_filter.mp hr).1
  have appears := CNF.mem_vars.mpr ⟨r,inMapped,t,lit⟩
  obtain ⟨w,old,equal⟩ := (CanonicalResidual.ProjectionWidth.CommonQuotient.mapped_vars ..).mp appears
  have noGuard : w ≠ s.1 := fun eq => CNF.notMem_vars_restrict f s.1 b (eq ▸ old)
  have fin := CNF.vars_restrict_subset (List.mem_toFinset.mpr old)
  have initial : w ∈ f.vars := List.mem_toFinset.mp (Finset.mem_erase.mp fin).2
  change chosen s ks b w = v at equal
  by_cases inside : w ∈ names s
  · have retained := equal ▸ chosen_for_cover inside (ok.2.1 w inside)
    exact ⟨off_guard (ok.1 retained),.inl retained⟩
  · rw [chosen_outside ok.1 b inside] at equal
    subst v
    exact ⟨noGuard,.inr ⟨initial,inside⟩⟩

theorem phase_image_sat {s : Switch} {ks : Keys} {b : Bool} (ok : PhaseKeys s b ks) (f : CNF Nat) :
    (image s ks b f).Satisfiable ↔ ∃ a,InPhase s b a ∧ f.eval a = true := by
  constructor
  · rintro ⟨a,good⟩
    let pinned := Function.update a s.1 b
    have pin : pinned s.1 = b := by simp [pinned]
    have preserved : (image s ks b f).eval pinned = true := by
      rw [← good]
      apply CNF.eval_congr
      intro v used
      exact Function.update_of_ne (phase_image_vars ok used).1 _ _
    rw [image_eval s ks b f pinned pin] at preserved
    exact ⟨SignedPropagationSubstitution.restore (substAt s ks b) pinned,restore_phase ok pin,preserved⟩
  · rintro ⟨a,on,good⟩
    refine ⟨a,?_⟩
    rw [image_eval s ks b f a (phase_guard on),restore_is_identity on ok.1]
    exact good

def completedImages (s : Switch) (ks : Keys) (f : CNF Nat) : Residual :=
  (image s (finishPhase s ks false) false f,image s (finishPhase s ks true) true f)

theorem completedImages_exact {s : Switch} {ks : Keys} (ok : Partial s ks) (f : CNF Nat) :
    Satisfiable (completedImages s ks f) ↔ ∃ a,Admits s a ∧ f.eval a = true := by
  simp only [Satisfiable,completedImages,phase_image_sat (finish_valid ok _)]
  constructor
  · rintro (⟨a,h,good⟩ | ⟨a,h,good⟩)
    · exact ⟨a,⟨false,h⟩,good⟩
    · exact ⟨a,⟨true,h⟩,good⟩
  · rintro ⟨a,⟨b,h⟩,good⟩
    cases b
    · exact .inl ⟨a,h,good⟩
    · exact .inr ⟨a,h,good⟩

end CanonicalResidual.ConditionalPartitionParity.Transversal
