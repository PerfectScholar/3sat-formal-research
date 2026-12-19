import ResidualTernaryControlBoundaryWide

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_exact)

def normalize (s : State) : State := (s.1.dedup,s.2)

theorem normalize_holds (s : State) (a : Assignment) : Holds (normalize s) a ↔ Holds s a := by
  simp only [Holds,normalize,CNF.eval_eq_true_iff,List.mem_dedup]

theorem normalize_scope (s : State) : stateNames (normalize s) ⊆ stateNames s := by
  intro v hv
  rcases List.mem_append.mp hv with fromFrame | fromBank
  · obtain ⟨r,hr,d,hl⟩ := CNF.mem_vars.mp fromFrame
    exact List.mem_append_left _ (CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,d,hl⟩)
  · exact List.mem_append_right _ fromBank

theorem normalize_checked {s : State} (valid : CheckedInput s) : CheckedInput (normalize s) :=
  ⟨fun r hr => valid.1 r (List.mem_dedup.mp hr),valid.2⟩

def offer (s : State) (b : Block) : Option State :=
  let c := layout s b
  (inspect c.1).map fun g => normalize (splice c g)

def pick (s : State) : Option State := s.2.findSome? (offer s)

def step (s : State) : State := (pick s).getD s

def close (s : State) : State := step^[s.2.length] (normalize s)

theorem offer_spec {s : State} {b : Block} {t : State} (ok : offer s b = some t) :
    inspect (layout s b).1 = some (message (layout s b).1) ∧ t = normalize (Boundary.reduce (layout s b)) := by
  cases h : inspect (layout s b).1 with
  | none => simp [offer,h] at ok
  | some g =>
    have same := inspect_message h
    subst g
    exact ⟨rfl,by simpa [offer,h,Boundary.reduce,eq_comm] using ok⟩

theorem step_cases (s : State) : (pick s = none ∧ step s = s) ∨
    ∃ b ∈ s.2, inspect (layout s b).1 = some (message (layout s b).1) ∧
      step s = normalize (Boundary.reduce (layout s b)) := by
  cases h : pick s with
  | none => exact .inl ⟨rfl,by simp [step,h]⟩
  | some t =>
    obtain ⟨b,hb,ok⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨pass,cut⟩ := offer_spec ok
    exact .inr ⟨b,hb,pass,by simpa [step,h] using cut⟩

theorem reduce_readback {s : State} {b : Block} (valid : CheckedInput s) (hb : b ∈ s.2)
    {g : CNF Nat} (pass : inspect (layout s b).1 = some g) (a : Assignment) :
    Holds (normalize (splice (layout s b) g)) a ↔
      ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames (normalize (splice (layout s b) g)), t v = a v := by
  have inner : Binary (layout s b).1.1.1 := fun r hr => valid.1 r (List.mem_filter.mp hr).1
  obtain ⟨lo,hi⟩ := valid.2 b hb
  rw [normalize_holds,splice_readback hb a (inspect_exact inner lo hi pass a)]
  have names' : g.vars ⊆ (layout s b).1.2 := by
    rw [inspect_message pass]
    intro v hv
    obtain ⟨r,hr,d,hl⟩ := CNF.mem_vars.mp hv
    exact (message_spec hr).2 (v,d) hl
  have cut : stateNames (normalize (splice (layout s b) g)) ⊆ bankNames (layout s b).2.2 :=
    fun _ hv => splice_scope s b names' (normalize_scope _ hv)
  apply exists_congr fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h v hv => h v (cut hv),fun h v hv => h v (List.mem_append_right _ hv)⟩

theorem step_law (s : State) (valid : CheckedInput s) :
    CheckedInput (step s) ∧ stateNames (step s) ⊆ stateNames s ∧ ∀ a : Assignment,
      Holds (step s) a ↔ ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames (step s), t v = a v := by
  rcases step_cases s with ⟨_,same⟩ | ⟨b,hb,pass,next⟩
  · rw [same]
    exact ⟨valid,(fun _ h => h),fun a =>
      ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,fun ⟨_,yes,pins⟩ => agrees_state pins yes⟩⟩
  · rw [next]
    have kept : (layout s b).2.2.Sublist s.2 := List.filter_sublist
    have scope : stateNames (normalize (Boundary.reduce (layout s b))) ⊆ bankNames (layout s b).2.2 :=
      fun _ hv => Boundary.reduce_scope s b (normalize_scope _ hv)
    exact ⟨normalize_checked (Boundary.reduce_checked valid),fun _ hv =>
      List.mem_append_right _ ((kept.flatMap names).subset (scope hv)),reduce_readback valid hb pass⟩

theorem rounds_readback {s : State} (valid : CheckedInput s) (n : Nat) :
    CheckedInput (step^[n] s) ∧ ∀ a : Assignment, Holds (step^[n] s) a ↔
      ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames (step^[n] s), t v = a v := by
  induction n with
  | zero =>
    exact ⟨valid,fun a => ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,fun ⟨_,yes,pins⟩ => agrees_state pins yes⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨valid',subset,law⟩ := step_law (step^[n] s) ih.1
    refine ⟨valid',fun a => ⟨?_,?_⟩⟩
    · intro yes
      obtain ⟨w,smaller,pins⟩ := (law a).mp yes
      obtain ⟨t,source,prior⟩ := (ih.2 w).mp smaller
      exact ⟨t,source,fun v hv => (prior v (subset hv)).trans (pins v hv)⟩
    · rintro ⟨t,source,pins⟩
      exact (law a).mpr ⟨t,(ih.2 t).mpr ⟨t,source,fun _ _ => rfl⟩,pins⟩

theorem close_readback {s : State} (valid : CheckedInput s) (a : Assignment) :
    Holds (close s) a ↔ ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames (close s), t v = a v := by
  exact ((rounds_readback (normalize_checked valid) s.2.length).2 a).trans
    (exists_congr fun t => and_congr_left' (normalize_holds s t))

theorem close_exact {s : State} (valid : CheckedInput s) :
    (∃ a, Holds (close s) a) ↔ ∃ t : Assignment, Holds s t := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨t,old,_⟩ := (close_readback valid a).mp yes
    exact ⟨t,old⟩
  · rintro ⟨t,old⟩
    exact ⟨t,(close_readback valid t).mpr ⟨t,old,fun _ _ => rfl⟩⟩

theorem step_smaller {s : State} (first : pick s ≠ none) : (step s).2.length < s.2.length := by
  rcases step_cases s with ⟨none',_⟩ | ⟨b,hb,_,next⟩
  · exact (first none').elim
  · rw [next]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨b,hb,by simp⟩

theorem close_terminal (s : State) : pick (close s) = none := by
  have stop (n : Nat) (q : State) (fuel : q.2.length ≤ n) : pick (step^[n] q) = none := by
    induction n generalizing q with
    | zero =>
      change pick q = none
      by_contra h
      have := step_smaller h
      omega
    | succ n ih =>
      by_cases none' : pick q = none
      · rw [Function.iterate_fixed (show step q = q by simp [step,none'])]
        exact none'
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have := step_smaller none'; omega)
  exact stop _ (normalize s) le_rfl

theorem terminal_nonbinary {s : State} (valid : CheckedInput s) {b : Block} (hb : b ∈ (close s).2) :
    ¬ ∃ g : CNF Nat, Binary g ∧ ∀ a, g.eval a = true ↔ Projection (layout (close s) b).1 a := by
  have no := List.findSome?_eq_none_iff.mp (close_terminal s) b hb
  have checked : CheckedInput (close s) := (rounds_readback (normalize_checked valid) s.2.length).1
  have inner : Binary (layout (close s) b).1.1.1 := fun r hr => checked.1 r (List.mem_filter.mp hr).1
  obtain ⟨lo,hi⟩ := checked.2 b hb
  have absent : inspect (layout (close s) b).1 = none := by
    cases h : inspect (layout (close s) b).1 with
    | none => rfl
    | some g => simp [offer,h] at no
  intro exists'
  have pass := (inspect_iff_binary inner lo hi).mpr exists'
  simp [absent] at pass

def attempt (k : Nat) (f : CNF Nat) : Option Bool := finish k (close (prepare f))

theorem attempt_exact (k : Nat) (f : CNF Nat) {b : Bool} (ok : attempt k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have valid : CheckedInput (prepare f) := load_checked _
  have reduced : CheckedInput (close (prepare f)) := (rounds_readback (normalize_checked valid) _).1
  exact (finish_exact k reduced ok).trans ((close_exact valid).trans
    ((exists_congr (prepare_exact f)).trans (legalize_exact f)))

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  (attempt k f).orElse fun _ => Boundary.decideCNF k f

theorem decideCNF_exact (k : Nat) (f : CNF Nat) {b : Bool} (found : decideCNF k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt k f with
  | none => exact Boundary.decideCNF_exact k f (by simpa [decideCNF,h] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using found
    subst c
    exact attempt_exact k f h

theorem decideCNF_retains (k : Nat) (f : CNF Nat) {b : Bool}
    (found : Boundary.decideCNF k f = some b) : decideCNF k f = some b := by
  cases h : attempt k f with
  | none => simpa [decideCNF,h] using found
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact k f h).trans (Boundary.decideCNF_exact k f found).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide
