import ResidualTernaryControlFeedbackNative

/-! Learn binary consequences of at most two complete control groups. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

def four (f : CNF Nat) (b c : Block) : List (CNF Nat) :=
  [(f ++ b.1) ++ c.1,(f ++ b.1) ++ c.2,(f ++ b.2) ++ c.1,(f ++ b.2) ++ c.2]

def panels (bank : List Block) (f : CNF Nat) : List (List (CNF Nat)) :=
  bank.flatMap fun b => bank.map (four f b)

def admits (tests : List (List (CNF Nat))) (f : CNF Nat) (r : Clause Nat) : Bool :=
  f.contains r || tests.any fun ps => JointPhaseHull.common ps r

def teach (p : State) (f : CNF Nat) : CNF Nat :=
  let tests := panels p.2 f
  p.1.filter (admits tests f)

def train (s : State) : CNF Nat := (teach (plan s))^[(catalog s).length] (seed s)

theorem four_exact (f : CNF Nat) (b c : Block) (a : Assignment) :
    (∃ p ∈ four f b c, p.eval a = true) ↔ f.eval a = true ∧ Model b a ∧ Model c a := by
  simp only [four,Model,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
    CNF.eval_append,Bool.and_eq_true]
  tauto

theorem four_binary {f : CNF Nat} {b c : Block}
    (wf : Binary f) (wb : Binary b.1 ∧ Binary b.2) (wc : Binary c.1 ∧ Binary c.2) :
    ∀ p ∈ four f b c, Binary p := by
  have append' {x y : CNF Nat} (hx : Binary x) (hy : Binary y) : Binary (x ++ y) :=
    fun r h => (List.mem_append.mp h).elim (hx r) (hy r)
  intro p hp
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact append' (append' wf wb.1) wc.1
  · exact append' (append' wf wb.1) wc.2
  · exact append' (append' wf wb.2) wc.1
  · exact append' (append' wf wb.2) wc.2

theorem panel_exact {f : CNF Nat} {b c : Block} (wf : Binary f)
    (wb : Binary b.1 ∧ Binary b.2) (wc : Binary c.1 ∧ Binary c.2) (r : Clause Nat) :
    JointPhaseHull.common (four f b c) r = true ↔
      ∀ a : Assignment, f.eval a = true → Model b a → Model c a → r.eval a = true := by
  rw [JointPhaseHull.common_spec (four_binary wf wb wc)]
  constructor
  · intro proof a hf hb hc
    obtain ⟨p,hp,yes⟩ := (four_exact f b c a).mpr ⟨hf,hb,hc⟩
    exact proof p hp a yes
  · intro proof p hp a yes
    obtain ⟨hf,hb,hc⟩ := (four_exact f b c a).mp ⟨p,hp,yes⟩
    exact proof a hf hb hc

theorem panels_mem {bank : List Block} {f : CNF Nat} {ps : List (CNF Nat)} :
    ps ∈ panels bank f ↔ ∃ b ∈ bank, ∃ c ∈ bank, four f b c = ps := by
  simp only [panels,List.mem_flatMap,List.mem_map]

theorem admits_exact {bank : List Block} {f : CNF Nat} (wf : Binary f)
    (width : ∀ b ∈ bank, Binary b.1 ∧ Binary b.2) (r : Clause Nat) :
    admits (panels bank f) f r = true ↔ r ∈ f ∨ ∃ b ∈ bank, ∃ c ∈ bank,
      ∀ a : Assignment, f.eval a = true → Model b a → Model c a → r.eval a = true := by
  simp only [admits,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,panels_mem]
  apply or_congr_right
  constructor
  · rintro ⟨ps,⟨b,hb,c,hc,rfl⟩,ok⟩
    exact ⟨b,hb,c,hc,(panel_exact wf (width b hb) (width c hc) r).mp ok⟩
  · rintro ⟨b,hb,c,hc,yes⟩
    exact ⟨four f b c,⟨b,hb,c,hc,rfl⟩,(panel_exact wf (width b hb) (width c hc) r).mpr yes⟩

theorem teach_extends {p : State} {f : CNF Nat} (closed : f ⊆ p.1) : f ⊆ teach p f :=
  fun _ hr => List.mem_filter.mpr ⟨closed hr,Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr hr))⟩

private theorem implies_of_subset {f g : CNF Nat} (sub : f ⊆ g) (a : Assignment) (yes : g.eval a = true) :
    f.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (sub hr)

theorem teach_mono {p : State} (bank : ∀ b ∈ p.2, Binary b.1 ∧ Binary b.2)
    {f g : CNF Nat} (wf : Binary f) (wg : Binary g) (sub : f ⊆ g) : teach p f ⊆ teach p g := by
  intro r hr
  obtain ⟨listed,hit⟩ := List.mem_filter.mp hr
  refine List.mem_filter.mpr ⟨listed,(admits_exact wg bank r).mpr ?_⟩
  rcases (admits_exact wf bank r).mp hit with old | ⟨b,hb,c,hc,fromPair⟩
  · exact Or.inl (sub old)
  · exact Or.inr ⟨b,hb,c,hc,fun a hf => fromPair a (implies_of_subset sub a hf)⟩

theorem teach_holds {s : State} {f : CNF Nat} (wide : Binary f) (valid : CheckedInput s)
    (inside : f ⊆ catalog s) (a : Assignment) :
    Holds (teach (plan s) f,s.2) a ↔ Holds (f,s.2) a := by
  constructor
  · rintro ⟨base,all⟩
    exact ⟨implies_of_subset (teach_extends inside) a base,all⟩
  · rintro ⟨base,all⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,all⟩
    intro r hr
    rcases (admits_exact wide valid.2 r).mp (List.mem_filter.mp hr).2 with old | ⟨b,hb,c,hc,learned⟩
    · exact (CNF.eval_eq_true_iff ..).mp base r old
    · exact learned a base (all b hb) (all c hc)

theorem rounds_sublist (s : State) (n : Nat) :
    ((teach (plan s))^[n] (seed s)).Sublist (catalog s) := by
  cases n with
  | zero => exact List.filter_sublist
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

theorem rounds_binary (s : State) (n : Nat) : Binary ((teach (plan s))^[n] (seed s)) :=
  fun _ h => (catalog_mem.mp ((rounds_sublist s n).subset h)).1

theorem train_binary (s : State) : Binary (train s) := rounds_binary s (catalog s).length

theorem train_sublist (s : State) : (train s).Sublist (catalog s) := rounds_sublist s (catalog s).length

private theorem grows {p : State} {f : CNF Nat} (sub : f.Sublist p.1) : f.Sublist (teach p f) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨f,sub,(List.filter_eq_self.mpr ?_).symm⟩
  exact fun c used => (List.mem_filter.mp (teach_extends sub.subset used)).2

private theorem stop_after (p : State) (n : Nat) (f : CNF Nat) (sub : f.Sublist p.1)
    (fuel : p.1.length ≤ f.length + n) : teach p ((teach p)^[n] f) = (teach p)^[n] f := by
  induction n generalizing f with
  | zero =>
    change teach p f = f
    have extends' := grows (p := p) sub
    have h := extends'.length_le
    have size : (teach p f).length ≤ p.1.length := List.length_filter_le ..
    exact (extends'.eq_of_length (by omega)).symm
  | succ n ih =>
    by_cases fixed : teach p f = f
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · have extends' := grows (p := p) sub
      have strict : f.length < (teach p f).length := by
        by_contra! notStrict
        have q := extends'.length_le
        exact fixed (extends'.eq_of_length (by omega)).symm
      rw [Function.iterate_succ_apply]
      exact ih _ List.filter_sublist (by omega)

theorem train_fixed (s : State) : teach (plan s) (train s) = train s :=
  stop_after (plan s) (catalog s).length (seed s) List.filter_sublist (Nat.le_add_left ..)

theorem rounds_holds (s : State) (valid : CheckedInput s) (n : Nat) (a : Assignment) :
    Holds ((teach (plan s))^[n] (seed s),s.2) a ↔ Holds s a := by
  induction n with
  | zero =>
    change (seed s).eval a = true ∧ _ ↔ s.1.eval a = true ∧ _
    simp only [CNF.eval_eq_true_iff,seed_mem valid.1]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (teach_holds (rounds_binary s n) valid (rounds_sublist s n).subset a).trans ih

theorem train_holds (s : State) (valid : CheckedInput s) (a : Assignment) :
    Holds (train s,s.2) a ↔ Holds s a := rounds_holds s valid (catalog s).length a

theorem train_includes (s : State) (short : Binary s.1) : s.1 ⊆ train s := by
  have carry (n) : seed s ⊆ (teach (plan s))^[n] (seed s) := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => teach_extends (rounds_sublist s n).subset (ih h)
  exact fun _ h => carry _ ((seed_mem short).mpr h)

theorem train_least {s : State} (valid : CheckedInput s) {g : CNF Nat} (wide : Binary g)
    (ext : s.1 ⊆ g) (stable : teach (plan s) g ⊆ g) : train s ⊆ g := by
  have every (n) : (teach (plan s))^[n] (seed s) ⊆ g := by
    induction n with
    | zero => exact fun _ h => ext ((seed_mem valid.1).mp h)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => stable (teach_mono (p := plan s) valid.2 (rounds_binary s n) wide ih h)
  exact every _

theorem train_consequence {s : State} {b c : Block} (valid : CheckedInput s)
    (hb : b ∈ s.2) (hc : c ∈ s.2) {r : Clause Nat} (inside : r ∈ catalog s)
    (entails : ∀ a : Assignment, (train s).eval a = true → Model b a → Model c a → r.eval a = true) :
    r ∈ train s := by
  rw [← train_fixed s]
  exact List.mem_filter.mpr ⟨inside,(admits_exact (train_binary s) valid.2 r).mpr (Or.inr ⟨b,hb,c,hc,entails⟩)⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise
