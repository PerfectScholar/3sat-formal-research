import ResidualBinaryBankHullNative

/-! An unbounded family of satisfiable unit banks with a fixed compact binary hull. -/
namespace CanonicalResidual.BinaryBankHull.Barrier

open Cslib.Logic.PL
open BoundaryStates (MajorityClosed majority)
open GuardedCoreProjection (Projects)
open SignedPropagationSubstitution (tautology)

def Reverse (fs : Banks) : Prop := ∀ a : Nat → Bool,(hull fs).eval a = true → Models fs a

def Representable (fs : Banks) : Prop :=
  ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧ ∀ a : Nat → Bool,Projects g (names fs) a ↔ Models fs a

theorem reverse_iff_majority {fs : Banks} (wide : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) :
    Reverse fs ↔ MajorityClosed (Models fs) := by
  refine ⟨fun back a b c ha hb hc => ?_,fun h _ m => hull_reverse_of_majority wide h m⟩
  exact back _ (BinaryCoreSummary.widthTwo_majority (hull fs) (hull_width fs) _ _ _
    (hull_forward wide ha) (hull_forward wide hb) (hull_forward wide hc))

theorem reverse_iff_representable {fs : Banks} (wide : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) :
    Reverse fs ↔ Representable fs := by
  constructor
  · intro back
    refine ⟨hull fs,hull_width fs,fun a => ?_⟩
    constructor
    · rintro ⟨b,good,agree⟩
      exact (agrees_on_names agree).mp (back b good)
    · intro h
      exact ⟨a,hull_forward wide h,fun _ _ => rfl⟩
  · rintro ⟨g,fit,same⟩
    apply (reverse_iff_majority wide).mpr
    intro a b c ha hb hc
    exact (same _).mp (BinaryCoreSummary.projected_majority g (names fs) fit _ _ _
      ((same _).mpr ha) ((same _).mpr hb) ((same _).mpr hc))

def shift (v : Nat) : Nat := v+3

def flipped (l : Literal Nat) : Literal Nat := (shift l.1,!l.2)

def denial (r : Clause Nat) : CNF Nat := r.map fun l => [flipped l]

def gates : Banks := [[[(0,true)]],[[(1,true)]],[[(2,true)]]]

def build (f : CNF Nat) : Banks := gates ++ f.map denial

theorem built_count (f : CNF Nat) : (build f).length = f.length + 3 := by
  rw [build,List.length_append,List.length_map]
  change 3 + f.length = f.length + 3
  omega

theorem denial_eval (r : Clause Nat) (a : Nat → Bool) :
    (denial r).eval a = true ↔ r.eval (a ∘ shift) = false := by
  simp only [denial,CNF.eval_eq_true_iff,Clause.eval_eq_false_iff,List.forall_mem_map]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  simp [flipped,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem build_meaning (f : CNF Nat) (a : Nat → Bool) :
    Models (build f) a ↔ a 0 = true ∨ a 1 = true ∨ a 2 = true ∨ f.eval (a ∘ shift) = false := by
  classical
  have negative : (∃ r ∈ f,r.eval (a ∘ shift) = false) ↔ f.eval (a ∘ shift) = false := by
    constructor
    · rintro ⟨r,used,off⟩
      exact Bool.eq_false_iff.mpr fun yes =>
        Bool.false_ne_true (off.symm.trans ((CNF.eval_eq_true_iff ..).mp yes r used))
    · intro no
      have fails : ¬ ∀ r ∈ f,r.eval (a ∘ shift) = true := fun each =>
        Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mpr each))
      obtain ⟨r,bad⟩ := not_forall.mp fails
      obtain ⟨used,off⟩ := not_imp.mp bad
      exact ⟨r,used,Bool.eq_false_iff.mpr off⟩
  constructor
  · rintro ⟨g,used,model⟩
    rcases List.mem_append.mp used with gate | blocked
    · simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at gate
      rcases gate with rfl | rfl | rfl <;>
        simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at model ⊢
      · exact Or.inl model
      · exact Or.inr (Or.inl model)
      · exact Or.inr (Or.inr (Or.inl model))
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp blocked
      exact Or.inr (Or.inr (Or.inr (negative.mp ⟨r,hr,(denial_eval r a).mp model⟩)))
  · rintro (h | h | h | bad)
    · refine ⟨[[(0,true)]],List.mem_append_left _ (by simp [gates]),?_⟩
      simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
    · refine ⟨[[(1,true)]],List.mem_append_left _ (by simp [gates]),?_⟩
      simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
    · refine ⟨[[(2,true)]],List.mem_append_left _ (by simp [gates]),?_⟩
      simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
    · obtain ⟨r,hr,badRow⟩ := negative.mpr bad
      exact ⟨denial r,List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩),(denial_eval r a).mpr badRow⟩

theorem all_unit (f : CNF Nat) : ∀ g ∈ build f,∀ c ∈ g,c.length = 1 := by
  intro g used c here
  rcases List.mem_append.mp used with gate | rest
  · simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at gate
    rcases gate with rfl | rfl | rfl <;> simp at here <;> subst c <;> rfl
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp rest
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp here
    rfl

theorem shape_binary (f : CNF Nat) : ∀ g ∈ build f,∀ r ∈ g,r.length ≤ 2 :=
  fun g used r here => by rw [all_unit f g used r here]; decide

def lifted (a : Nat → Bool) (gate : Nat) (v : Nat) : Bool :=
  if v < 3 then v == gate else a (v-3)

theorem lifted_source (a : Nat → Bool) (gate : Nat) : lifted a gate ∘ shift = a := by
  funext v
  simp [lifted,shift]

theorem universally_iff_unsat (f : CNF Nat) : (∀ a : Nat → Bool,Models (build f) a) ↔ ¬ f.Satisfiable := by
  constructor
  · rintro every ⟨a,yes⟩
    have hit := (build_meaning f _).mp (every (lifted a 3))
    have off₀ : lifted a 3 0 = false := rfl
    have off₁ : lifted a 3 1 = false := rfl
    have off₂ : lifted a 3 2 = false := rfl
    simp [off₀,off₁,off₂,lifted_source,yes] at hit
  · intro no a
    exact (build_meaning f a).mpr (Or.inr (Or.inr (Or.inr (Bool.eq_false_iff.mpr fun hit => no ⟨_,hit⟩))))

theorem majority_iff_unsat (f : CNF Nat) : MajorityClosed (Models (build f)) ↔ ¬ f.Satisfiable := by
  constructor
  · rintro closed ⟨a,yes⟩
    have m₀ : Models (build f) (lifted a 0) := (build_meaning f _).mpr (Or.inl rfl)
    have m₁ : Models (build f) (lifted a 1) := (build_meaning f _).mpr (Or.inr (Or.inl rfl))
    have m₂ : Models (build f) (lifted a 2) := (build_meaning f _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    let b v := majority (lifted a 0 v) (lifted a 1 v) (lifted a 2 v)
    have shifted : b ∘ shift = a := by
      funext v
      have h (i : Nat) : lifted a i (shift v) = a v := congrFun (lifted_source a i) v
      change majority (lifted a 0 (shift v)) (lifted a 1 (shift v)) (lifted a 2 (shift v)) = a v
      simp [h,majority]
    have off₀ : b 0 = false := rfl
    have off₁ : b 1 = false := rfl
    have off₂ : b 2 = false := rfl
    have impossible := (build_meaning f b).mp (closed _ _ _ m₀ m₁ m₂)
    simp [off₀,off₁,off₂,shifted,yes] at impossible
  · intro no _ _ _ _ _ _
    exact (universally_iff_unsat f).mpr no _

private theorem missing_gate {r : Clause Nat} (size : r.length ≤ 2) :
    ∃ v < 3,v ∉ r.map Prod.fst := by
  classical
  by_contra no
  have sub : ([0,1,2] : List Nat) ⊆ r.map Prod.fst := by
    intro v hv
    by_contra absent
    have small : v < 3 := by simp at hv; omega
    exact no ⟨v,small,absent⟩
  have count := (List.nodup_cons.mpr (by decide) : ([0,1,2] : List Nat).Nodup).length_le_of_subset sub
  simp at count
  omega

theorem only_tautological {f : CNF Nat} {r : Clause Nat} (used : r ∈ hull (build f)) :
    tautology r = true := by
  apply (SilentPivot.tautology_iff_eval r).mpr
  intro a
  obtain ⟨gate,small,absent⟩ := missing_gate (hull_width _ r used)
  let b := Function.update a gate true
  have bit : b gate = true := by simp [b]
  have live : Models (build f) b := by
    apply (build_meaning f b).mpr
    have slot : gate = 0 ∨ gate = 1 ∨ gate = 2 := by omega
    rcases slot with rfl | rfl | rfl
    · exact Or.inl bit
    · exact Or.inr (Or.inl bit)
    · exact Or.inr (Or.inr (Or.inl bit))
  have model := (entails_iff (shape_binary f) r).mp (List.mem_filter.mp used).2 b live
  obtain ⟨l,here,yes⟩ := (Clause.eval_eq_true_iff ..).mp model
  have different : l.1 ≠ gate := fun eq => absent (List.mem_map.mpr ⟨l,here,eq⟩)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,here,by simpa [b,Function.update_of_ne different] using yes⟩

theorem fixed_compact_hull (f : CNF Nat) : compact (hull (build f)) = [] := by
  have absent : ([] : Clause Nat) ∉ hull (build f) := by
    intro used
    have impossible := (SilentPivot.tautology_iff_eval []).mp (only_tautological used) (fun _ => false)
    simp at impossible
  have no : (hull (build f)).contains [] = false := Bool.eq_false_iff.mpr
    (fun h => absent (List.contains_iff_mem.mp h))
  unfold compact
  rw [no]
  apply List.filter_eq_nil_iff.mpr
  intro r used
  simp [keep,only_tautological used]

theorem reverse_iff_unsat (f : CNF Nat) : Reverse (build f) ↔ ¬f.Satisfiable :=
  (reverse_iff_majority (shape_binary f)).trans (majority_iff_unsat f)

def UnitShape (fs : Banks) : Prop :=
  ∀ g ∈ fs,g.length ≤ 3 ∧ (∀ r ∈ g,r.length = 1) ∧ g.Satisfiable

theorem build_unit_shape {f : CNF Nat} (shape : f.IsExactThreeDistinct) : UnitShape (build f) := by
  intro g used
  refine ⟨?_,all_unit f g used,?_⟩
  · rcases List.mem_append.mp used with gate | rest
    · simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at gate
      rcases gate with rfl | rfl | rfl <;> decide
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
      obtain ⟨_,_,_,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (shape r hr)
      exact le_rfl
  · rcases List.mem_append.mp used with gate | rest
    · simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at gate
      rcases gate with rfl | rfl | rfl <;> exact ⟨fun _ => true,by decide⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
      obtain ⟨l,m,n,rfl,first,second,third⟩ := Clause.isExactThreeDistinct_iff.mp (shape r hr)
      let a (v : Nat) := if v = shift l.1 then !l.2 else if v = shift m.1 then !m.2 else !n.2
      have step₁ : shift m.1 ≠ shift l.1 := by unfold shift; omega
      have step₂ : shift n.1 ≠ shift l.1 := by unfold shift; omega
      have step₃ : shift n.1 ≠ shift m.1 := by unfold shift; omega
      refine ⟨a,?_⟩
      simp [denial,flipped,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
        a,step₁,step₂,step₃]

end CanonicalResidual.BinaryBankHull.Barrier
