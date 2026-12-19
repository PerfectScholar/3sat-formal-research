import ResidualTernaryControlFeedback

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_exact)

def covered (f : CNF Nat) (b : Block) : Bool := JointPhaseCover.covers (f,[b.1,b.2])

theorem covered_exact {f : CNF Nat} (wide : Binary f) (b : Block) :
    covered f b = true ↔ ∀ a : Assignment, f.eval a = true → Model b a := by
  rw [covered,JointPhaseCover.covers_spec _ _ (by simp) wide]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  simp only [Model,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,rfl | rfl,yes⟩
    · exact Or.inl yes
    · exact Or.inr yes
  · rintro (left | right)
    · exact ⟨_,Or.inl rfl,left⟩
    · exact ⟨_,Or.inr rfl,right⟩

theorem train_consequence {s : State} {b : Block} (valid : CheckedInput s) (used : b ∈ s.2)
    {r : Clause Nat} (inside : r ∈ catalog s)
    (entails : ∀ a : Assignment, (train s).eval a = true → Model b a → r.eval a = true) :
    r ∈ train s := by
  rw [← train_fixed s]
  obtain ⟨bl,br⟩ := valid.2 b used
  exact List.mem_filter.mpr ⟨inside,Bool.or_eq_true_iff.mpr
    (Or.inr (List.any_eq_true.mpr ⟨b,used,(common_exact (train_binary s) bl br r).mpr entails⟩))⟩

private theorem train_labels (s : State) : (train s).flatten ⊆ labels s := by
  intro l hl
  obtain ⟨r,hr,seen⟩ := List.mem_flatten.mp hl
  exact (catalog_mem.mp ((train_sublist s).subset hr)).2 l seen

private theorem local_scope {s : State} {f : CNF Nat} {b : Block} (bg : f.flatten ⊆ labels s) (used : b ∈ s.2) :
    JointPhaseHull.vocabulary (phases f b) ⊆ labels s := by
  have side (r : CNF Nat) (inB : r.flatten ⊆ blockLabels b) : (f ++ r).flatten ⊆ labels s := by
    intro l hl
    rw [List.flatten_append,List.mem_append] at hl
    exact hl.elim (fun h => bg h) (fun h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,used,inB h⟩))
  intro l hl
  obtain ⟨p,hp,bit⟩ := JointPhaseHull.vocabulary_spec.mp hl
  have options : p = f ++ b.1 ∨ p = f ++ b.2 := by simpa [phases] using hp
  rcases options with rfl | rfl
  · exact side b.1 (fun _ h => List.mem_append_left _ h) bit
  · exact side b.2 (fun _ h => List.mem_append_right _ h) bit

theorem summary_in_train {s : State} (valid : CheckedInput s) {b : Block} (used : b ∈ s.2)
    {f g : CNF Nat} (bg : f.flatten ⊆ labels s) (stronger : f ⊆ train s)
    (summary' : summary f b = some g) : g ⊆ train s := by
  intro r hr
  have lits (l) (hl : l ∈ r) : l ∈ labels s :=
    local_scope bg used (JointPhaseHull.hull_literals ((JointPhaseHull.checked_sublist summary').subset hr) hl)
  refine train_consequence valid used (catalog_mem.mpr ⟨summary_binary summary' r hr,lits⟩) ?_
  intro a base model
  have old : f.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp base c (stronger hc)
  exact (CNF.eval_eq_true_iff ..).mp ((summary_exact summary' a).mpr ⟨old,model⟩) r hr

theorem closed_summary {s : State} (valid : CheckedInput s) {b : Block} (used : b ∈ s.2) :
    covered (train s) b = true ↔ (summary (train s) b).isSome = true := by
  have width := train_binary s
  constructor
  · intro safe
    have keeps := (covered_exact width b).mp safe
    obtain ⟨bl,br⟩ := valid.2 b used
    exact summary_complete width bl br width (fun a => ⟨fun h => ⟨h,keeps a h⟩,And.left⟩)
  · intro yes
    cases result : summary (train s) b with
    | none => simp [result] at yes
    | some g =>
      have sub := summary_in_train valid used (train_labels s) (fun _ h => h) result
      apply (covered_exact width b).mpr
      intro a frame
      have reduced := (CNF.eval_eq_true_iff ..).mpr (fun c hc => (CNF.eval_eq_true_iff ..).mp frame c (sub hc))
      exact ((summary_exact result a).mp reduced).2

def residual (s : State) : State :=
  let f := train s
  (f,s.2.filter fun b => !(covered f b))

theorem residual_exact (s : State) (valid : CheckedInput s) (a : Assignment) :
    Holds (residual s) a ↔ Holds s a := by
  rw [← train_holds s valid a]
  constructor
  · rintro ⟨base,all⟩
    refine ⟨base,fun b hb => ?_⟩
    by_cases ok : covered (train s) b = true
    · exact (covered_exact (train_binary s) b).mp ok a base
    · have kept : b ∈ (residual s).2 := List.mem_filter.mpr ⟨hb,by simp [ok]⟩
      exact all b kept
  · rintro ⟨base,all⟩
    exact ⟨base,fun b hb => all b (List.mem_filter.mp hb).1⟩

theorem residual_checked {s : State} (valid : CheckedInput s) : CheckedInput (residual s) :=
  ⟨train_binary s,fun b hb => valid.2 b (List.mem_filter.mp hb).1⟩

theorem reachable_frame_in_train {s t : State} (valid : CheckedInput s) (run : Reach s t) :
    t.1 ⊆ train s := by
  induction run with
  | start => exact train_includes s valid.1
  | @next t b f prior used check ih =>
    have base : t.1.flatten ⊆ labels s :=
      fun _ h => (reach_shape prior).1 (List.mem_append_left _ h)
    exact summary_in_train valid ((reach_sublist prior).subset used) base ih check

theorem residual_sublist_of_reach {s t : State} (valid : CheckedInput s) (run : Reach s t) :
    (residual s).2.Sublist t.2 := by
  induction run with
  | start => exact List.filter_sublist
  | @next t b f prior used check ih =>
    have sub : f ⊆ train s := reachable_frame_in_train valid (.next prior used check)
    have ok : covered (train s) b = true := (covered_exact (train_binary s) b).mpr fun a base =>
      ((summary_exact check a).mp ((CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp base r (sub hr))).2
    have missing : b ∉ (residual s).2 := by
      intro member
      have conflict := (List.mem_filter.mp member).2
      change !(covered (train s) b) = true at conflict
      simp [ok] at conflict
    have kept : ((residual s).2.filter (· != b)) = (residual s).2 := by
      apply List.filter_eq_self.mpr
      intro c hc
      have apart : c ≠ b := fun same => missing (same ▸ hc)
      simp [apart]
    have transfer := ih.filter (· != b)
    rw [kept] at transfer
    exact transfer

theorem bank_bound (s : State) (valid : CheckedInput s) : (residual s).2.length ≤ (close s).2.length :=
  (residual_sublist_of_reach valid (rounds_reach s s.2.length)).length_le

def attempt (k : Nat) (f : CNF Nat) : Option Bool := finish k (residual (prepare f))

theorem attempt_exact (k : Nat) (f : CNF Nat) {b : Bool} (found : attempt k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have valid : CheckedInput (prepare f) := load_checked _
  exact (finish_exact k (residual_checked valid) found).trans
    ((exists_congr fun a => (residual_exact (prepare f) valid a).trans (prepare_exact f a)).trans (legalize_exact f))

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  (attempt k f).orElse fun _ => Elimination.decideCNF k f

theorem decideCNF_exact (k : Nat) (f : CNF Nat) {b : Bool} (found : decideCNF k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt k f with
  | none => exact Elimination.decideCNF_exact k f (by simpa [decideCNF,h] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using found
    subst c
    exact attempt_exact k f h

theorem decideCNF_retains (k : Nat) (f : CNF Nat) {b : Bool} (found : Elimination.decideCNF k f = some b) :
    decideCNF k f = some b := by
  cases h : attempt k f with
  | none => simpa [decideCNF,h] using found
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact k f h).trans (Elimination.decideCNF_exact k f found).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback
