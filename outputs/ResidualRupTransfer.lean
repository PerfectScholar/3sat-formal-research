import ResidualTrieRupChunks

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

open KernelRup (Holds Lit Row TrueOn opposite)

structure Transfer where
  need : Row
  give : Row
  deriving DecidableEq

def Transfer.admits (t : Transfer) (facts : Lit → Prop) : Prop := ∀ l ∈ t.need, facts l

def Transfer.adds (t : Transfer) (facts : Lit → Prop) (l : Lit) : Prop := facts l ∨ l ∈ t.give

def Transfer.thenDo (x y : Transfer) : Transfer :=
  ⟨(x.need ++ y.need.filter (fun l => !decide (l ∈ x.give))).eraseDups,
    (x.give ++ y.give).eraseDups⟩

theorem Transfer.admits_thenDo (x y : Transfer) (facts : Lit → Prop) :
    (x.thenDo y).admits facts ↔ x.admits facts ∧ y.admits (x.adds facts) := by
  simp only [Transfer.admits, Transfer.adds, Transfer.thenDo, List.mem_eraseDups, List.mem_append,
    List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h
    refine ⟨fun l hx => h l (.inl hx), ?_⟩
    intro l hy
    by_cases gave : l ∈ x.give
    · exact .inr gave
    · exact .inl (h l (.inr ⟨hy, gave⟩))
  · rintro ⟨hx, hy⟩ l (seen | ⟨seen, notGave⟩)
    · exact hx l seen
    · exact (hy l seen).resolve_right notGave

theorem Transfer.adds_thenDo (x y : Transfer) (facts : Lit → Prop) (l : Lit) :
    (x.thenDo y).adds facts l ↔ y.adds (x.adds facts) l := by
  simp [Transfer.adds, Transfer.thenDo, or_assoc]

theorem Transfer.thenDo_assoc (x y z : Transfer) (facts : Lit → Prop) :
    ((x.thenDo y).thenDo z).admits facts ↔ (x.thenDo (y.thenDo z)).admits facts := by
  simp only [admits_thenDo]
  have same : (x.thenDo y).adds facts = y.adds (x.adds facts) :=
    funext fun l => propext (adds_thenDo x y facts l)
  rw [same, and_assoc]

def Transfer.empty : Transfer := ⟨[], []⟩

def Transfer.unit (row : Row) (pivot : Lit) : Transfer :=
  ⟨row.filter (fun l => l != pivot), [opposite pivot]⟩

def Transfer.fold (hints : List (Row × Lit)) (last : Transfer) : Transfer :=
  hints.foldr (fun (row, pivot) later => (unit row pivot).thenDo later) last

theorem Transfer.unit_admits (row : Row) (pivot : Lit) (facts : Trie) :
    (unit row pivot).admits (fun l => blockedAt facts l = true) ↔
      (row.all fun l => l == pivot || blockedAt facts l) = true := by
  simp only [admits, unit, List.mem_filter, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h l seen
    by_cases eq : l = pivot
    · exact .inl eq
    · exact .inr (h l ⟨seen, eq⟩)
  · intro h l seen
    exact (h l seen.1).resolve_left seen.2

theorem verify_eq_admits_fold (facts : Trie) (conflict : Row) (hints : List (Row × Lit)) :
    verify facts conflict hints = true ↔
      (Transfer.fold hints ⟨conflict, []⟩).admits (fun l => blockedAt facts l = true) := by
  induction hints generalizing facts with
  | nil => simp [verify, Transfer.fold, Transfer.admits, List.all_eq_true]
  | cons head tail ih =>
    obtain ⟨row, pivot⟩ := head
    rw [verify, Bool.and_eq_true, ih]
    change _ ↔ ((Transfer.unit row pivot).thenDo (Transfer.fold tail ⟨conflict, []⟩)).admits _
    rw [Transfer.admits_thenDo, Transfer.unit_admits]
    simp [Transfer.admits, Transfer.adds, Transfer.unit, blockedAt_block]

def Transfer.Sound (a : Nat → Bool) (t : Transfer) : Prop :=
  t.admits (fun l => ¬ TrueOn a l) → ∀ l ∈ t.give, ¬ TrueOn a l

theorem Transfer.Sound.thenDo {a : Nat → Bool} {x y : Transfer}
    (hx : x.Sound a) (hy : y.Sound a) : (x.thenDo y).Sound a := by
  intro accepted l offered
  obtain ⟨first, second⟩ := (admits_thenDo ..).mp accepted
  have gave := hx first
  have ready : y.admits (fun l => ¬ TrueOn a l) := by
    intro p hp
    exact (second p hp).elim id (gave p)
  have inEither : l ∈ x.give ∨ l ∈ y.give := by simpa [Transfer.thenDo] using offered
  exact inEither.elim (gave l) (hy ready l)

theorem Transfer.unit_sound {a : Nat → Bool} {row : Row} (pivot : Lit)
    (holds : Holds a row) : (unit row pivot).Sound a := by
  intro ready l inGive
  have same : l = opposite pivot := List.mem_singleton.mp inGive
  subst l
  obtain ⟨other, seen, on⟩ := holds
  by_cases e : other = pivot
  · subst other
    intro off
    exact (by decide : ∀ b : Bool, b ≠ !b) pivot.2 (on.symm.trans off)
  · exact (ready other (by simp [unit, seen, e]) on).elim

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup.verify_eq_admits_fold
