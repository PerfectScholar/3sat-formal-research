import ResidualTernaryControlEliminationEntryNative

/-! Binary consequences of uneliminated control groups over a fixed catalog. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

def catalog (s : State) : CNF Nat :=
  JointPhaseHull.unaryRows (labels s).dedup ++ JointPhaseHull.pairedRows (labels s).dedup

theorem catalog_mem {s : State} {r : Clause Nat} :
    r ∈ catalog s ↔ r.length ≤ 2 ∧ ∀ l ∈ r, l ∈ labels s := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rs⟩⟩⟩ <;>
    simp [catalog,JointPhaseHull.unaryRows,JointPhaseHull.pairedRows,List.mem_flatMap]

def plan (s : State) : State := (catalog s,s.2)

def seed (s : State) : CNF Nat := (catalog s).filter fun r => s.1.contains r

def admits (bank : List Block) (frame : CNF Nat) (r : Clause Nat) : Bool :=
  frame.contains r || bank.any fun b => JointPhaseHull.common (phases frame b) r

def teach (p : State) (f : CNF Nat) : CNF Nat := p.1.filter (admits p.2 f)

def train (s : State) : CNF Nat := (teach (plan s))^[(catalog s).length] (seed s)

theorem seed_mem {s : State} (short : Binary s.1) {r : Clause Nat} : r ∈ seed s ↔ r ∈ s.1 := by
  constructor
  · intro h
    exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨catalog_mem.mpr ⟨short r h,?_⟩,List.contains_iff_mem.mpr h⟩
    intro l hl
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨r,h,hl⟩)

theorem phases_binary {f : CNF Nat} {b : Block} (wide : Binary f) (bl : Binary b.1) (br : Binary b.2) :
    ∀ g ∈ phases f b, Binary g := by
  intro g hg r hr
  have branch : g = f ++ b.1 ∨ g = f ++ b.2 := by simpa [phases] using hg
  rcases branch with rfl | rfl
  · exact (List.mem_append.mp hr).elim (wide r) (bl r)
  · exact (List.mem_append.mp hr).elim (wide r) (br r)

theorem common_exact {f : CNF Nat} {b : Block} (wide : Binary f) (bl : Binary b.1) (br : Binary b.2)
    (r : Clause Nat) : JointPhaseHull.common (phases f b) r = true ↔
      ∀ a : Assignment, f.eval a = true → Model b a → r.eval a = true := by
  rw [JointPhaseHull.common_spec (phases_binary wide bl br)]
  constructor
  · intro entails a base m
    obtain ⟨p,hp,yes⟩ := (phases_exact f b a).mpr ⟨base,m⟩
    exact entails p hp a yes
  · intro entails p hp a yes
    obtain ⟨base,m⟩ := (phases_exact f b a).mp ⟨p,hp,yes⟩
    exact entails a base m

theorem teach_extends {p : State} {f : CNF Nat} (inside : f ⊆ p.1) : f ⊆ teach p f :=
  fun _ hr => List.mem_filter.mpr ⟨inside hr,Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr hr))⟩

theorem teach_mono {p : State} (bank : ∀ b ∈ p.2, Binary b.1 ∧ Binary b.2)
    {f g : CNF Nat} (wf : Binary f) (wg : Binary g) (sub : f ⊆ g) : teach p f ⊆ teach p g := by
  intro r hr
  obtain ⟨pool,yes⟩ := List.mem_filter.mp hr
  refine List.mem_filter.mpr ⟨pool,?_⟩
  rcases Bool.or_eq_true_iff.mp yes with old | derived
  · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp old))))
  · obtain ⟨b,hb,implies⟩ := List.any_eq_true.mp derived
    obtain ⟨bl,br⟩ := bank b hb
    have reflected := (common_exact wf bl br r).mp implies
    have strengthened := (common_exact wg bl br r).mpr (fun a h => reflected a
      ((CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp h c (sub hc)))
    exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨b,hb,strengthened⟩))

theorem teach_holds {s : State} {f : CNF Nat} (wide : Binary f)
    (bank : ∀ b ∈ s.2, Binary b.1 ∧ Binary b.2)
    (inside : f ⊆ catalog s) (a : Assignment) :
    Holds (teach (plan s) f,s.2) a ↔ Holds (f,s.2) a := by
  constructor
  · rintro ⟨base,m⟩
    exact ⟨(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp base r (teach_extends inside hr),m⟩
  · rintro ⟨base,m⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,m⟩
    intro r hr
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2 with old | derived
    · exact (CNF.eval_eq_true_iff ..).mp base r (List.contains_iff_mem.mp old)
    · obtain ⟨b,hb,result⟩ := List.any_eq_true.mp derived
      obtain ⟨bl,br⟩ := bank b hb
      exact (common_exact wide bl br r).mp result a base (m b hb)

theorem rounds_canonical (s : State) (n : Nat) :
    ∃ test : Clause Nat → Bool, (teach (plan s))^[n] (seed s) = (catalog s).filter test := by
  cases n with
  | zero => exact ⟨_,rfl⟩
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact ⟨_,rfl⟩

theorem rounds_sublist (s : State) (n : Nat) : ((teach (plan s))^[n] (seed s)).Sublist (catalog s) := by
  obtain ⟨test,e⟩ := rounds_canonical s n
  rw [e]
  exact List.filter_sublist

theorem rounds_binary (s : State) (n : Nat) : Binary ((teach (plan s))^[n] (seed s)) :=
  fun _ h => (catalog_mem.mp ((rounds_sublist s n).subset h)).1

private theorem filter_sublist_of_subset {α : Type} {xs : List α} {p q : α → Bool}
    (sub : xs.filter p ⊆ xs.filter q) : (xs.filter p).Sublist (xs.filter q) := by
  have test (x) (hx : x ∈ xs) (hp : p x = true) : q x = true :=
    (List.mem_filter.mp (sub (List.mem_filter.mpr ⟨hx,hp⟩))).2
  clear sub
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rec' := ih (fun y hy => test y (List.mem_cons_of_mem _ hy))
    by_cases h : p x = true
    · have yes := test x List.mem_cons_self h
      simpa [List.filter_cons,h,yes] using List.Sublist.cons_cons x rec'
    · by_cases yes : q x = true
      · simpa [List.filter_cons,h,yes] using List.Sublist.cons x rec'
      · simpa [List.filter_cons,h,yes] using rec'

private theorem teach_grows {p : State} {f : CNF Nat} (form : ∃ t, f = p.1.filter t) :
    f.Sublist (teach p f) := by
  obtain ⟨test,eq⟩ := form
  have sub := teach_extends (p := p) (f := f) (by
    rw [eq]
    exact (List.filter_sublist : (p.1.filter test).Sublist p.1).subset)
  unfold teach at *
  rw [eq] at sub ⊢
  exact filter_sublist_of_subset sub

private theorem stop_after (p : State) (n : Nat) (f : CNF Nat) (form : ∃ t, f = p.1.filter t)
    (fuel : p.1.length ≤ f.length + n) : teach p ((teach p)^[n] f) = (teach p)^[n] f := by
  induction n generalizing f with
  | zero =>
    change teach p f = f
    have sub := teach_grows (p := p) form
    have size : (teach p f).length ≤ p.1.length := List.length_filter_le ..
    have ran := sub.length_le
    exact (sub.eq_of_length (by omega)).symm
  | succ n ih =>
    by_cases fixed : teach p f = f
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · have sub := teach_grows (p := p) form
      have strict : f.length < (teach p f).length := by
        by_contra! h
        exact fixed (sub.eq_of_length (by have := sub.length_le; omega)).symm
      rw [Function.iterate_succ_apply]
      exact ih _ ⟨_,rfl⟩ (by omega)

theorem train_fixed (s : State) : teach (plan s) (train s) = train s :=
  stop_after (plan s) (catalog s).length (seed s) ⟨_,rfl⟩ (Nat.le_add_left ..)

theorem train_binary (s : State) : Binary (train s) := rounds_binary s (catalog s).length

theorem train_sublist (s : State) : (train s).Sublist (catalog s) := rounds_sublist s (catalog s).length

theorem rounds_holds (s : State) (valid : CheckedInput s) (n : Nat) (a : Assignment) :
    Holds ((teach (plan s))^[n] (seed s),s.2) a ↔ Holds s a := by
  induction n with
  | zero =>
    change (seed s).eval a = true ∧ _ ↔ s.1.eval a = true ∧ _
    simp only [CNF.eval_eq_true_iff,seed_mem valid.1]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (teach_holds (rounds_binary s n) valid.2 (rounds_sublist s n).subset a).trans ih

theorem train_holds (s : State) (valid : CheckedInput s) (a : Assignment) :
    Holds (train s,s.2) a ↔ Holds s a := rounds_holds s valid (catalog s).length a

theorem train_includes (s : State) (short : Binary s.1) : s.1 ⊆ train s := by
  have carry (n) : seed s ⊆ (teach (plan s))^[n] (seed s) := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => teach_extends (rounds_sublist s n).subset (ih h)
  exact fun _ h => carry _ (seed_mem short |>.mpr h)

theorem train_least {s : State} (valid : CheckedInput s) {g : CNF Nat} (wide : Binary g)
    (ext : s.1 ⊆ g) (stable : teach (plan s) g ⊆ g) : train s ⊆ g := by
  have every (n) : (teach (plan s))^[n] (seed s) ⊆ g := by
    induction n with
    | zero => exact fun _ h => ext (seed_mem valid.1 |>.mp h)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => stable (teach_mono (p := plan s) valid.2 (rounds_binary s n) wide ih h)
  exact every _

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback
