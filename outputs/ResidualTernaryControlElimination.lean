import ResidualTernaryContextControlsNative
import ResidualJointPhaseHullNative

/-! Eliminate complete control groups against the evolving binary frame. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

abbrev Block := CNF Nat × CNF Nat
abbrev State := CNF Nat × List Block
abbrev Assignment := Nat → Bool

def Model (b : Block) (a : Assignment) : Prop := b.1.eval a = true ∨ b.2.eval a = true

def Holds (s : State) (a : Assignment) : Prop := s.1.eval a = true ∧ ∀ b ∈ s.2, Model b a

def phases (f : CNF Nat) (b : Block) : List (CNF Nat) := [f ++ b.1,f ++ b.2]

def summary (f : CNF Nat) (b : Block) : Option (CNF Nat) := JointPhaseHull.checked (phases f b)

theorem phases_exact (f : CNF Nat) (b : Block) (a : Assignment) :
    (∃ p ∈ phases f b, p.eval a = true) ↔ f.eval a = true ∧ Model b a := by
  simp only [phases,Model,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
    CNF.eval_append,Bool.and_eq_true]
  tauto

theorem summary_exact {f : CNF Nat} {b : Block} {g : CNF Nat} (ok : summary f b = some g)
    (a : Assignment) : g.eval a = true ↔ f.eval a = true ∧ Model b a :=
  (JointPhaseHull.checked_exact ok a).trans (phases_exact f b a)

theorem summary_binary {f : CNF Nat} {b : Block} {g : CNF Nat} (ok : summary f b = some g) :
    Binary g := fun r hr => JointPhaseHull.hull_binary r ((JointPhaseHull.checked_sublist ok).subset hr)

theorem summary_complete {f : CNF Nat} {b : Block} (bf : Binary f) (bl : Binary b.1) (br : Binary b.2)
    {g : CNF Nat} (bg : Binary g) (exact' : ∀ a, g.eval a = true ↔ f.eval a = true ∧ Model b a) :
    (summary f b).isSome = true := by
  apply JointPhaseHull.checked_complete (by simp [phases]) ?_ bg
    (fun a => (exact' a).trans (phases_exact f b a).symm)
  intro p hp r hr
  have part : p = f ++ b.1 ∨ p = f ++ b.2 := by simpa [phases] using hp
  rcases part with rfl | rfl
  · exact (List.mem_append.mp hr).elim (bf r) (bl r)
  · exact (List.mem_append.mp hr).elim (bf r) (br r)

theorem summary_persists {f g h : CNF Nat} {b : Block} (old : summary f b = some h)
    (width : Binary g) (bl : Binary b.1) (br : Binary b.2)
    (stronger : ∀ a, g.eval a = true → f.eval a = true) :
    (summary g b).isSome = true := by
  have short : Binary (g ++ h) := fun r hr => (List.mem_append.mp hr).elim (width r) (summary_binary old r)
  apply summary_complete width bl br short
  intro a
  rw [CNF.eval_append,Bool.and_eq_true,summary_exact old]
  exact ⟨fun h' => ⟨h'.1,h'.2.2⟩,fun h' => ⟨h'.1,stronger a h'.1,h'.2⟩⟩

def discard (s : State) (b : Block) (f : CNF Nat) : State := (f,s.2.filter (· != b))

theorem discard_mem {s : State} {b c : Block} {f : CNF Nat} :
    c ∈ (discard s b f).2 ↔ c ∈ s.2 ∧ c ≠ b := by simp [discard]

theorem discard_exact {s : State} {b : Block} {f : CNF Nat} (used : b ∈ s.2)
    (ok : summary s.1 b = some f) (a : Assignment) : Holds (discard s b f) a ↔ Holds s a := by
  change f.eval a = true ∧ _ ↔ _
  rw [summary_exact ok]
  constructor
  · rintro ⟨⟨base,model⟩,rest⟩
    refine ⟨base,fun c hc => ?_⟩
    by_cases same : c = b
    · exact same.symm ▸ model
    · exact rest c (discard_mem.mpr ⟨hc,same⟩)
  · rintro ⟨base,all⟩
    exact ⟨⟨base,all b used⟩,fun c hc => all c (discard_mem.mp hc).1⟩

def pick (s : State) : Option Block := s.2.find? fun b => (summary s.1 b).isSome

def applyBlock (s : State) (b : Block) : State := (summary s.1 b).elim s (discard s b)

def step (s : State) : State := (pick s).elim s (applyBlock s)

def close (s : State) : State := step^[s.2.length] s

theorem pick_spec {s : State} {b : Block} (found : pick s = some b) :
    b ∈ s.2 ∧ ∃ f, summary s.1 b = some f := by
  have yes := List.find?_some (p := fun b => (summary s.1 b).isSome) found
  refine ⟨List.mem_of_find?_eq_some found,?_⟩
  cases eq : summary s.1 b with
  | none => simp [eq] at yes
  | some f => exact ⟨f,rfl⟩

theorem step_cases (s : State) : (pick s = none ∧ step s = s) ∨
    ∃ b ∈ s.2, ∃ f, summary s.1 b = some f ∧ step s = discard s b f := by
  cases h : pick s with
  | none => exact Or.inl ⟨rfl,by simp [step,h]⟩
  | some b =>
    obtain ⟨used,f,ok⟩ := pick_spec h
    exact Or.inr ⟨b,used,f,ok,by simp [step,applyBlock,h,ok]⟩

theorem step_smaller {s : State} (h : pick s ≠ none) : (step s).2.length < s.2.length := by
  rcases step_cases s with ⟨stop,_⟩ | ⟨b,used,f,_,next⟩
  · exact (h stop).elim
  · rw [next]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨b,used,by simp⟩

inductive Reach (origin : State) : State → Prop where
  | start : Reach origin origin
  | next {s : State} {b : Block} {f : CNF Nat} :
      Reach origin s → b ∈ s.2 → summary s.1 b = some f → Reach origin (discard s b f)

theorem rounds_reach (s : State) (n : Nat) : Reach s (step^[n] s) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases step_cases (step^[n] s) with ⟨_,eq⟩ | ⟨b,used,f,ok,eq⟩
    · simpa only [eq] using ih
    · rw [eq]
      exact .next ih used ok

theorem reach_holds {s t : State} (run : Reach s t) (a : Assignment) : Holds t a ↔ Holds s a := by
  induction run with
  | start => rfl
  | next _ used ok ih => exact (discard_exact used ok a).trans ih

theorem reach_sublist {s t : State} (run : Reach s t) : t.2.Sublist s.2 := by
  induction run with
  | start => exact List.Sublist.refl _
  | next _ _ _ ih => exact List.filter_sublist.trans ih

theorem reach_binary {s t : State} (run : Reach s t) (wide : Binary s.1) : Binary t.1 := by
  cases run with
  | start => exact wide
  | next _ _ ok => exact summary_binary ok

private theorem stop_after (n : Nat) (s : State) (fuel : s.2.length ≤ n) : pick (step^[n] s) = none := by
  induction n generalizing s with
  | zero =>
    change pick s = none
    by_contra yes
    have := step_smaller yes
    omega
  | succ n ih =>
    by_cases h : pick s = none
    · rw [Function.iterate_fixed (show step s = s by simp [step,h])]
      exact h
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have := step_smaller h; omega)

def Terminal (s : State) : Prop := ∀ b ∈ s.2, summary s.1 b = none

theorem close_terminal (s : State) : Terminal (close s) := by
  have stop := stop_after s.2.length s le_rfl
  intro b used
  change pick (close s) = none at stop
  have none := List.find?_eq_none.mp stop b used
  cases h : summary (close s).1 b <;> simp_all

theorem reach_frame {s t : State} (run : Reach s t) (a : Assignment) :
    t.1.eval a = true ↔ s.1.eval a = true ∧ ∀ b ∈ s.2, b ∉ t.2 → Model b a := by
  induction run with
  | start => exact ⟨fun h => ⟨h,fun _ present gone => (gone present).elim⟩,And.left⟩
  | @next t goneBlock f prior used ok ih =>
    change f.eval a = true ↔ _
    rw [summary_exact ok,ih]
    constructor
    · rintro ⟨⟨base,gone⟩,model⟩
      refine ⟨base,fun b hb miss => ?_⟩
      by_cases same : b = goneBlock
      · exact same.symm ▸ model
      · exact gone b hb (fun old => miss (discard_mem.mpr ⟨old,same⟩))
    · rintro ⟨base,all⟩
      refine ⟨⟨base,fun b hb old => all b hb (fun h => old (discard_mem.mp h).1)⟩,?_⟩
      exact all _ ((reach_sublist prior).subset used) (fun h => (discard_mem.mp h).2 rfl)

def CheckedInput (s : State) : Prop := Binary s.1 ∧ ∀ b ∈ s.2, Binary b.1 ∧ Binary b.2

theorem terminal_minimal {s t u : State} (valid : CheckedInput s) (left : Reach s t)
    (right : Reach s u) (stop : Terminal u) : u.2 ⊆ t.2 := by
  induction left with
  | start => exact (reach_sublist right).subset
  | @next t b f prior used ok ih =>
    intro c hc
    have inT := ih hc
    apply discard_mem.mpr
    refine ⟨inT,?_⟩
    intro same
    subst c
    have width := reach_binary right valid.1
    have branch := valid.2 b ((reach_sublist prior).subset used)
    have stronger (a) (yes : u.1.eval a = true) : t.1.eval a = true := by
      obtain ⟨base,all⟩ := (reach_frame right a).mp yes
      exact (reach_frame prior a).mpr ⟨base,fun c hc past => all c hc (fun here => past (ih here))⟩
    have pass := summary_persists ok width branch.1 branch.2 stronger
    rw [stop b hc] at pass
    contradiction

theorem terminal_confluence {s t u : State} (valid : CheckedInput s) (left : Reach s t) (right : Reach s u)
    (lstop : Terminal t) (rstop : Terminal u) :
    (∀ b, b ∈ t.2 ↔ b ∈ u.2) ∧ ∀ a, t.1.eval a = u.1.eval a := by
  have l := terminal_minimal valid right left lstop
  have r := terminal_minimal valid left right rstop
  refine ⟨fun _ => ⟨fun h => l h,fun h => r h⟩,fun a => Bool.eq_iff_iff.mpr ?_⟩
  rw [reach_frame left,reach_frame right]
  exact and_congr_right fun _ => ⟨fun h b hb no => h b hb (fun hit => no (l hit)),
    fun h b hb no => h b hb (fun hit => no (r hit))⟩

def blockLabels (b : Block) : List (Literal Nat) := b.1.flatten ++ b.2.flatten

def labels (s : State) : List (Literal Nat) := s.1.flatten ++ s.2.flatMap blockLabels

private theorem vocabulary_inside {s : State} {b : Block} (used : b ∈ s.2) :
    JointPhaseHull.vocabulary (phases s.1 b) ⊆ labels s := by
  intro l hl
  obtain ⟨p,hp,seen⟩ := JointPhaseHull.vocabulary_spec.mp hl
  have side : p = s.1 ++ b.1 ∨ p = s.1 ++ b.2 := by simpa [phases] using hp
  rcases side with rfl | rfl
  · rw [List.flatten_append,List.mem_append] at seen
    exact seen.elim (List.mem_append_left _) (fun h => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨b,used,List.mem_append_left _ h⟩))
  · rw [List.flatten_append,List.mem_append] at seen
    exact seen.elim (List.mem_append_left _) (fun h => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨b,used,List.mem_append_right _ h⟩))

theorem reach_shape {s t : State} (run : Reach s t) :
    labels t ⊆ labels s ∧ t.1.length ≤ s.1.length + (1 + (labels s).length + (labels s).length^2) ∧
      ∀ r ∈ t.1, r ∈ s.1 ∨ r.length ≤ 2 := by
  induction run with
  | start =>
    exact ⟨fun _ h => h,Nat.le_add_right ..,fun _ h => Or.inl h⟩
  | @next t b f _ used ok ih =>
    have scope := vocabulary_inside used
    have kept := JointPhaseHull.checked_sublist ok
    refine ⟨?_,?_,fun r hr => Or.inr (summary_binary ok r hr)⟩
    · intro l hl
      apply ih.1
      rcases List.mem_append.mp hl with frame | rest
      · obtain ⟨r,hr,bit⟩ := List.mem_flatten.mp frame
        exact scope (JointPhaseHull.hull_literals (kept.subset hr) bit)
      · obtain ⟨d,hd,bit⟩ := List.mem_flatMap.mp rest
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,(discard_mem.mp hd).1,bit⟩)
    · have count := kept.length_le.trans ((List.filter_sublist (p := JointPhaseHull.common (phases t.1 b))).length_le)
      rw [JointPhaseHull.candidates_length] at count
      have small : (JointPhaseHull.vocabulary (phases t.1 b)).length ≤ (labels s).length :=
        (List.nodup_dedup _).length_le_of_subset (fun _ h => ih.1 (scope h))
      exact count.trans ((Nat.add_le_add (Nat.add_le_add_left small 1) (Nat.pow_le_pow_left small 2)).trans
        (Nat.le_add_left ..))

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination
