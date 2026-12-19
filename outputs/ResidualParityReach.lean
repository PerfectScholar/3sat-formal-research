import ResidualUniformAutarky

/-! Propagate Boolean differences through a finite graph of signed states. -/
namespace CanonicalResidual.ParityReach

open Cslib.Logic.PL

abbrev Edge := Nat × Nat × Bool
abbrev Mark := Literal Nat
abbrev Problem := List Edge × List Mark

def copies (v : Nat) : List Mark := [(v,false),(v,true)]

def states (p : Problem) : List Mark :=
  p.1.flatMap (fun e => copies e.1 ++ copies e.2.1) ++ p.2.flatMap (fun a => copies a.1)

def adjacent (edges : List Edge) (a b : Mark) : Bool :=
  edges.any fun e => (e.2.2 == (a.2 ^^ b.2)) &&
    (((e.1 == a.1) && (e.2.1 == b.1)) || ((e.1 == b.1) && (e.2.1 == a.1)))

theorem adjacent_iff (edges : List Edge) (a b : Mark) : adjacent edges a b = true ↔
    (a.1,b.1,a.2 ^^ b.2) ∈ edges ∨ (b.1,a.1,a.2 ^^ b.2) ∈ edges := by
  constructor
  · intro hit
    obtain ⟨⟨u,v,k⟩,used,test⟩ := List.any_eq_true.mp hit
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at test
    rcases test with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl used
    · exact Or.inr used
  · intro hit
    rcases hit with a' | b'
    · exact List.any_eq_true.mpr ⟨_,a',by simp⟩
    · exact List.any_eq_true.mpr ⟨_,b',by simp⟩

theorem adjacent_symm {edges : List Edge} {a b : Mark} (h : adjacent edges a b = true) :
    adjacent edges b a = true := by
  rw [adjacent_iff,Bool.xor_comm,or_comm]
  exact (adjacent_iff ..).mp h

theorem mem_copies (v : Nat) (b : Bool) : (v,b) ∈ copies v := by
  cases b <;> simp [copies]

theorem left_live {p : Problem} {u v : Nat} {k : Bool} (e : (u,v,k) ∈ p.1) (b : Bool) :
    (u,b) ∈ states p :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,e,List.mem_append_left _ (mem_copies u b)⟩)

theorem right_live {p : Problem} {u v : Nat} {k : Bool} (e : (u,v,k) ∈ p.1) (b : Bool) :
    (v,b) ∈ states p :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,e,List.mem_append_right _ (mem_copies v b)⟩)

theorem anchor_live {p : Problem} {a : Mark} (ha : a ∈ p.2) (b : Bool) : (a.1,b) ∈ states p :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,mem_copies a.1 b⟩)

theorem adjacent_live {p : Problem} {a b : Mark} (edge : adjacent p.1 a b = true) : b ∈ states p := by
  rcases (adjacent_iff ..).mp edge with forward | back
  · exact right_live forward b.2
  · exact left_live back b.2

def grow (p : Problem) (seen : List Mark) : List Mark :=
  (states p).filter fun b => seen.contains b || seen.any (fun a => adjacent p.1 a b)

theorem mem_grow (p : Problem) (seen : List Mark) (b : Mark) : b ∈ grow p seen ↔
    b ∈ states p ∧ (b ∈ seen ∨ ∃ a ∈ seen, adjacent p.1 a b = true) := by
  simp [grow,Bool.or_eq_true,List.any_eq_true]

theorem grow_keeps {p : Problem} {seen : List Mark} (active : seen ⊆ states p) : seen ⊆ grow p seen :=
  fun _ hb => (mem_grow ..).mpr ⟨active hb,Or.inl hb⟩

theorem grow_active (p : Problem) (seen : List Mark) : grow p seen ⊆ states p :=
  fun _ h => (mem_grow ..).mp h |>.1

def Closed (p : Problem) (seen : List Mark) : Prop :=
  ∀ ⦃a b : Mark⦄, a ∈ seen → adjacent p.1 a b = true → b ∈ seen

theorem closed_iff {p : Problem} {seen : List Mark} : Closed p seen ↔ grow p seen ⊆ seen := by
  constructor
  · intro closed b hit
    rcases ((mem_grow ..).mp hit).2 with old | ⟨a,ha,edge⟩
    · exact old
    · exact closed ha edge
  · intro fixed a b ha edge
    exact fixed ((mem_grow ..).mpr ⟨adjacent_live edge,Or.inr ⟨a,ha,edge⟩⟩)

private theorem fs_subset {a b : List Mark} (h : a ⊆ b) : a.toFinset ⊆ b.toFinset :=
  fun _ eq => List.mem_toFinset.mpr (h (List.mem_toFinset.mp eq))

private theorem list_subset {a b : List Mark} (h : a.toFinset ⊆ b.toFinset) : a ⊆ b :=
  fun _ eq => List.mem_toFinset.mp (h (List.mem_toFinset.mpr eq))

private theorem closed_grow {p : Problem} {seen : List Mark} (active : seen ⊆ states p)
    (closed : Closed p seen) : Closed p (grow p seen) := by
  intro a b ha edge
  exact grow_keeps active (closed (closed_iff.mp closed ha) edge)

private theorem closed_iterate {p : Problem} {seen : List Mark} (active : seen ⊆ states p)
    (closed : Closed p seen) (k : Nat) : Closed p ((grow p)^[k] seen) := by
  induction k generalizing seen with
  | zero => exact closed
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (grow_active ..) (closed_grow active closed)

private theorem bound_enough {p : Problem} {seen : List Mark}
    (active : seen ⊆ states p) (n : Nat)
    (budget : (states p).toFinset.card ≤ n + seen.toFinset.card) :
    Closed p ((grow p)^[n] seen) := by
  induction n generalizing seen with
  | zero =>
    apply closed_iff.mpr
    have h := Finset.card_le_card (fs_subset (grow_active p seen))
    have same := Finset.eq_of_subset_of_card_le (fs_subset (grow_keeps active))
      (show (grow p seen).toFinset.card ≤ seen.toFinset.card by omega)
    change grow p seen ⊆ seen
    exact list_subset (by rw [same])
  | succ n ih =>
    by_cases fixed : Closed p seen
    · exact closed_iterate active fixed (n+1)
    · have differs : seen.toFinset ≠ (grow p seen).toFinset := by
        intro eq
        exact fixed (closed_iff.mpr (list_subset (by rw [eq])))
      have rises := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fs_subset (grow_keeps active),differs⟩)
      rw [Function.iterate_succ_apply]
      exact ih (grow_active ..) (by omega)

def closure (p : Problem) (seeds : List Mark) : List Mark :=
  (grow p)^[(states p).length] seeds

theorem closure_closed {p : Problem} {seeds : List Mark} (active : seeds ⊆ states p) :
    Closed p (closure p seeds) :=
  bound_enough active _ ((List.toFinset_card_le _).trans (Nat.le_add_right ..))

inductive Reach (edges : List Edge) (seeds : List Mark) : Mark → Prop where
  | start {a} : a ∈ seeds → Reach edges seeds a
  | step {a b} : Reach edges seeds a → adjacent edges a b = true → Reach edges seeds b

private theorem iterate_invariant {p : Problem} {seen : List Mark} (n : Nat)
    (active : seen ⊆ states p) :
    seen ⊆ (grow p)^[n] seen ∧ (grow p)^[n] seen ⊆ states p := by
  induction n generalizing seen with
  | zero => exact ⟨fun _ h => h,active⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨keeps,live⟩ := ih (grow_active p seen)
    exact ⟨fun _ h => keeps (grow_keeps active h),live⟩

private theorem iterate_reaches {p : Problem} {seeds seen : List Mark} (n : Nat)
    (valid : ∀ a ∈ seen, Reach p.1 seeds a) :
    ∀ a ∈ (grow p)^[n] seen, Reach p.1 seeds a := by
  induction n generalizing seen with
  | zero => exact valid
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    intro a ha
    rcases ((mem_grow ..).mp ha).2 with old | ⟨b,hb,edge⟩
    · exact valid a old
    · exact Reach.step (valid b hb) edge

theorem closure_exact {p : Problem} {seeds : List Mark} (active : seeds ⊆ states p) (a : Mark) :
    a ∈ closure p seeds ↔ Reach p.1 seeds a := by
  constructor
  · exact iterate_reaches _ (fun _ h => Reach.start h) a
  · intro h
    induction h with
    | start used => exact (iterate_invariant _ active).1 used
    | step _ edge ih => exact closure_closed active ih edge

def Solves (p : Problem) (m : Nat → Bool) : Prop :=
  (∀ e ∈ p.1, (m e.1 ^^ m e.2.1) = e.2.2) ∧ ∀ a ∈ p.2, m a.1 = a.2

private theorem adjacent_forces {p : Problem} {m : Nat → Bool}
    (eqs : ∀ e ∈ p.1, (m e.1 ^^ m e.2.1) = e.2.2)
    {a b : Mark} (link : adjacent p.1 a b = true) (ha : m a.1 = a.2) : m b.1 = b.2 := by
  have eq : (m a.1 ^^ m b.1) = (a.2 ^^ b.2) := by
    rcases (adjacent_iff ..).mp link with ab | ba
    · exact eqs _ ab
    · rw [Bool.xor_comm (m a.1) (m b.1)]
      exact eqs _ ba
  rw [ha] at eq
  obtain ⟨u,i⟩ := a
  obtain ⟨v,j⟩ := b
  change (i ^^ m v) = (i ^^ j) at eq
  change m v = j
  cases i <;> simpa using eq

theorem reach_forces {p : Problem} {seeds : List Mark} {m : Nat → Bool}
    (eqs : ∀ e ∈ p.1, (m e.1 ^^ m e.2.1) = e.2.2)
    (known : ∀ a ∈ seeds, m a.1 = a.2) {a : Mark} (path : Reach p.1 seeds a) : m a.1 = a.2 := by
  induction path with
  | start hit => exact known _ hit
  | step _ edge ih => exact adjacent_forces eqs edge ih

def anchored (p : Problem) : List Mark := closure p p.2

theorem anchored_forces {p : Problem} {m : Nat → Bool} (model : Solves p m)
    {a : Mark} (used : a ∈ anchored p) : m a.1 = a.2 :=
  reach_forces model.1 model.2 ((closure_exact (fun a ha => anchor_live ha a.2) a).mp used)

def conflict (seen : List Mark) : Bool := seen.any fun a => seen.contains (a.1,!a.2)

theorem conflict_iff (seen : List Mark) : conflict seen = true ↔
    ∃ v : Nat, (v,false) ∈ seen ∧ (v,true) ∈ seen := by
  constructor
  · intro yes
    obtain ⟨⟨v,b⟩,one,other⟩ := List.any_eq_true.mp yes
    have both := List.contains_iff_mem.mp other
    cases b
    · exact ⟨v,one,both⟩
    · exact ⟨v,both,one⟩
  · rintro ⟨v,no,yes⟩
    exact List.any_eq_true.mpr ⟨(v,false),no,List.contains_iff_mem.mpr yes⟩

theorem anchored_conflict {p : Problem} (bad : conflict (anchored p) = true) :
    ¬ ∃ m, Solves p m := by
  rintro ⟨m,model⟩
  obtain ⟨_,a,b⟩ := (conflict_iff ..).mp bad
  exact Bool.false_ne_true ((anchored_forces model a).symm.trans (anchored_forces model b))

end CanonicalResidual.ParityReach

#print axioms CanonicalResidual.ParityReach.closure_exact
#print axioms CanonicalResidual.ParityReach.anchored_conflict
