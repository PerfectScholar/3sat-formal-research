import ResidualTernaryControlFeedbackEntry
import ResidualTernaryControlEliminationExamples

/-! A bank of standalone genuine ternary clauses has no informative binary feedback from a full cube. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback

open Cslib.Logic.PL Cslib.Complexity

def ThreeDistinct (r : Row) : Prop :=
  r.1.1.1 ≠ r.1.2.1.1 ∧ r.1.1.1 ≠ r.1.2.2.1 ∧ r.1.2.1.1 ≠ r.1.2.2.1

def SingletonBank (s : State) : Prop :=
  ∀ b ∈ s.2, ∃ r : Row, b = blockFor [r] r.2.1 ∧ ThreeDistinct r

private theorem unmentioned {p : Row} (distinct : ThreeDistinct p) {r : Clause Nat} (width : r.length ≤ 2) :
    ∃ l ∈ literals p.1, ∀ l' ∈ r, l'.1 ≠ l.1 := by
  classical
  let scope := (literals p.1).map Prod.fst
  have nodup : scope.Nodup := by
    obtain ⟨xy,xz,yz⟩ := distinct
    simp [scope,literals,xy,xz,yz]
  have many : scope.length = 3 := rfl
  by_contra none
  have included : scope ⊆ r.map Prod.fst := by
    intro v used
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp used
    by_contra absent
    refine none ⟨l,hl,?_⟩
    intro l' hl' same
    apply absent
    exact List.mem_map.mpr ⟨l',hl',same.trans eq⟩
  have lower := nodup.length_le_of_subset included
  rw [many,List.length_map] at lower
  omega

theorem singleton_binary_consequence {p : Row} (distinct : ThreeDistinct p) {r : Clause Nat}
    (width : r.length ≤ 2)
    (implies : ∀ a : Assignment, Model (blockFor [p] p.2.1) a → r.eval a = true) :
    ∀ a : Assignment, r.eval a = true := by
  intro a
  obtain ⟨l,hl,silent⟩ := unmentioned distinct width
  let b := Function.update a l.1 l.2
  have model : Model (blockFor [p] p.2.1) b := (singleton_model p b).mpr
    ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [b]⟩)
  have same : r.eval b = r.eval a :=
    Clause.eval_congr fun m hm => Function.update_of_ne (silent m hm) _ _
  exact same ▸ implies b model

theorem singleton_rounds_taut {s : State} (valid : CheckedInput s) (single : SingletonBank s)
    (base : ∀ a : Assignment, s.1.eval a = true) (n : Nat) :
    ∀ a : Assignment, ((teach (plan s))^[n] (seed s)).eval a = true := by
  induction n with
  | zero =>
    intro a
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp (base a) r ((seed_mem valid.1).mp hr)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro a
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨listed,yes⟩ := List.mem_filter.mp hr
    rcases Bool.or_eq_true_iff.mp yes with old | learned
    · exact (CNF.eval_eq_true_iff ..).mp (ih a) r (List.contains_iff_mem.mp old)
    · obtain ⟨b,hb,implies⟩ := List.any_eq_true.mp learned
      obtain ⟨bl,br⟩ := valid.2 b hb
      obtain ⟨p,rfl,distinct⟩ := single b hb
      have consequence := (common_exact (rounds_binary s n) bl br r).mp implies
      exact singleton_binary_consequence distinct (catalog_mem.mp listed).1 (fun x => consequence x (ih x)) a

theorem singleton_train_taut {s : State} (valid : CheckedInput s) (single : SingletonBank s)
    (base : ∀ a : Assignment, s.1.eval a = true) :
    ∀ a : Assignment, (train s).eval a = true := singleton_rounds_taut valid single base (catalog s).length

theorem singleton_residual_bank {s : State} (valid : CheckedInput s) (single : SingletonBank s)
    (base : ∀ a : Assignment, s.1.eval a = true) : (residual s).2 = s.2 := by
  apply List.filter_eq_self.mpr
  intro b hb
  have no : covered (train s) b ≠ true := by
    intro ok
    obtain ⟨bl,br⟩ := valid.2 b hb
    have every (a : Assignment) : Model b a :=
      (covered_exact (train_binary s) b).mp ok a (singleton_train_taut valid single base a)
    have short : SemanticJointPivot.Binary ([] : CNF Nat) := by simp [SemanticJointPivot.Binary]
    have summary' := summary_complete (f := []) (b := b) short bl br short
      (fun a => ⟨fun h => ⟨h,every a⟩,And.left⟩)
    obtain ⟨p,rfl,xy,xz,yz⟩ := single b hb
    rw [distinct_singleton_declines p xy xz yz] at summary'
    contradiction
  simp [Bool.eq_false_iff.mpr no]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback
