import ResidualTernaryBoundaryBatch

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_exact)

theorem step_smaller {k : Nat} {s : State} (found : pick k s ≠ none) : (step k s).2.length < s.2.length := by
  rcases step_cases k s with ⟨no,_⟩ | ⟨take,ne,_,sub,g,_,next⟩
  · exact (found no).elim
  · obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil take ne
    rw [next]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨b,sub hb,by simp [hb]⟩

theorem step_law (k : Nat) (s : State) (valid : CheckedInput s) :
    CheckedInput (step k s) ∧ stateNames (step k s) ⊆ stateNames s ∧ ∀ a : Assignment,
      Holds (step k s) a ↔ ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames (step k s), t v = a v := by
  rcases step_cases k s with ⟨_,eq⟩ | ⟨take,_,fits,sub,g,checked,next⟩
  · rw [eq]
    exact ⟨valid,(fun _ h => h),fun a =>
      ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,fun ⟨_,yes,same⟩ => agrees_state same yes⟩⟩
  · rw [next]
    have eq := (Panel.inspect_some checked).2.1
    have short : Binary g := fun _ hr => (Panel.message_spec (eq ▸ hr)).1
    have scope : g.vars ⊆ (layout s take).1.2 := by
      intro v hv
      obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp hv
      exact (Panel.message_spec (eq ▸ hr)).2 (v,bit) hl
    refine ⟨commit_checked valid short,?_,commit_readback valid sub fits checked⟩
    intro v hv
    exact List.mem_append_right _ (((layout_bank s take).flatMap names).subset (commit_scope scope hv))

theorem rounds_readback (k : Nat) {s : State} (valid : CheckedInput s) (n : Nat) :
    CheckedInput ((step k)^[n] s) ∧ ∀ a : Assignment, Holds ((step k)^[n] s) a ↔
      ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames ((step k)^[n] s), t v = a v := by
  induction n with
  | zero =>
    exact ⟨valid,fun a => ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,fun ⟨_,yes,same⟩ => agrees_state same yes⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨valid',subset,law⟩ := step_law k ((step k)^[n] s) ih.1
    refine ⟨valid',fun a => ⟨?_,?_⟩⟩
    · intro yes
      obtain ⟨w,smaller,pins⟩ := (law a).mp yes
      obtain ⟨t,source,prior⟩ := (ih.2 w).mp smaller
      exact ⟨t,source,fun v hv => (prior v (subset hv)).trans (pins v hv)⟩
    · rintro ⟨t,source,pins⟩
      exact (law a).mpr ⟨t,(ih.2 t).mpr ⟨t,source,fun _ _ => rfl⟩,pins⟩

theorem close_checked (k : Nat) {s : State} (valid : CheckedInput s) : CheckedInput (close k s) :=
  (rounds_readback k (Wide.normalize_checked valid) s.2.length).1

theorem close_readback (k : Nat) {s : State} (valid : CheckedInput s) (a : Assignment) :
    Holds (close k s) a ↔ ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames (close k s), t v = a v :=
  ((rounds_readback k (Wide.normalize_checked valid) s.2.length).2 a).trans
    (exists_congr fun t => and_congr_left' (Wide.normalize_holds s t))

theorem close_exact (k : Nat) {s : State} (valid : CheckedInput s) :
    (∃ a, Holds (close k s) a) ↔ ∃ t : Assignment, Holds s t := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨t,old,_⟩ := (close_readback k valid a).mp yes
    exact ⟨t,old⟩
  · rintro ⟨t,old⟩
    exact ⟨t,(close_readback k valid t).mpr ⟨t,old,fun _ _ => rfl⟩⟩

theorem close_terminal (k : Nat) (s : State) : pick k (close k s) = none := by
  have stop (n : Nat) (q : State) (fuel : q.2.length ≤ n) : pick k ((step k)^[n] q) = none := by
    induction n generalizing q with
    | zero =>
      change pick k q = none
      by_contra h
      have := step_smaller h
      omega
    | succ n ih =>
      by_cases none' : pick k q = none
      · rw [Function.iterate_fixed (show step k q = q by simp [step,none'])]
        exact none'
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have := step_smaller none'; omega)
  exact stop _ (Wide.normalize s) le_rfl

theorem terminal_nonbinary (k : Nat) {s : State} (valid : CheckedInput s) {take : List Block}
    (nonempty : take ≠ []) (fits : take.length ≤ k) (sub : take ⊆ (close k s).2) :
    ¬ ∃ g : CNF Nat, Binary g ∧ ∀ a, g.eval a = true ↔ Panel.Projection (cutQuery k (layout (close k s) take) take) a := by
  let q := close k s
  have none' := List.findSome?_eq_none_iff.mp (close_terminal k s) take ((choices_spec _ _ _).mpr ⟨fits,sub⟩)
  have checked := close_checked k valid
  have good : take.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
  have enough : ¬ k < take.length := Nat.not_lt.mpr fits
  have absent : Panel.inspect (2^k) (cutQuery k (layout q take) take) = none := by
    cases h : Panel.inspect (2^k) (cutQuery k (layout q take) take) with
    | none => rfl
    | some g =>
      have abs : offer k q take = none := none'
      simp only [offer,good,enough,decide_false,Bool.false_or,Bool.false_eq_true,ite_false,h,Option.map_some,
        reduceCtorEq] at abs
  intro exact'
  have ok := (Panel.inspect_iff_binary (cut_binary k checked sub)).mpr
    ⟨panels_count k (layout q take).1.1 take,exact'⟩
  change (Panel.inspect (2^k) (cutQuery k (layout q take) take)).isSome = true at ok
  rw [absent] at ok
  contradiction

/-- If the whole remaining bank fits one batch, its empty interface admits a constant summary. -/
theorem terminal_small_empty {k : Nat} {q : State} (valid : CheckedInput q)
    (small : (close k q).2.length ≤ k) : (close k q).2 = [] := by
  let t := close k q
  by_contra no
  have hard := terminal_nonbinary k valid no small (fun _ h => h)
  let check := cutQuery k (layout t t.2) t.2
  have empty : check.2 = [] := by simp [check,cutQuery,layout,bankNames]
  have same (a : Assignment) : Panel.Projection check a ↔ Panel.Projection check (fun _ => false) := by
    simp [Panel.Projection,empty]
  apply hard
  by_cases result : Panel.Projection check (fun _ => false)
  · exact ⟨[],by simp [Binary],fun a => ⟨fun _ => (same a).mpr result,fun _ => rfl⟩⟩
  · refine ⟨[[]],by simp [Binary],fun a => ?_⟩
    change (CNF.eval a [[]] = true ↔ Panel.Projection check a)
    simp [CNF.eval_cons,Clause.eval_nil,(same a).not.mpr result]

def attempt (k cap : Nat) (f : CNF Nat) : Option Bool := finish cap (close k (prepare f))

theorem attempt_exact (k cap : Nat) (f : CNF Nat) {b : Bool} (ok : attempt k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have valid : CheckedInput (prepare f) := load_checked _
  exact (finish_exact cap (close_checked k valid) ok).trans ((close_exact k valid).trans
    ((exists_congr (prepare_exact f)).trans (legalize_exact f)))

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt k cap f).orElse fun _ => Wide.decideCNF cap f

theorem decideCNF_exact (k cap : Nat) (f : CNF Nat) {b : Bool} (found : decideCNF k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt k cap f with
  | none => exact Wide.decideCNF_exact cap f (by simpa [decideCNF,h] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using found
    subst c
    exact attempt_exact k cap f h

theorem decideCNF_retains (k cap : Nat) (f : CNF Nat) {b : Bool}
    (found : Wide.decideCNF cap f = some b) : decideCNF k cap f = some b := by
  cases h : attempt k cap f with
  | none => simpa [decideCNF,h] using found
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact k cap f h).trans (Wide.decideCNF_exact cap f found).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch
