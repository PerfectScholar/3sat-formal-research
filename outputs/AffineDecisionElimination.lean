import AffinePivotDefect
import Mathlib.Data.Nat.Choose.Basic

/-! Exact decision projection of a binary pivot in an affine CNF.
Each pivot-sensitive clause forbids one pivot value on an affine guard.
Two such clauses forbid both values exactly on their conflict equations. -/

namespace AffineDecisionElimination

open AffinePivotDefect

variable {V : Type} [AddCommGroup V] [Module F₂ V]

abbrev Witness (V : Type) [AddCommGroup V] [Module F₂ V] := V →ₗ[F₂] F₂
abbrev Equations (V : Type) := List (V × F₂)

def Holds (e : Equations V) (x : Witness V) : Prop :=
  ∀ row ∈ e, x row.1 = row.2

@[simp] theorem holds_nil (x : Witness V) : Holds [] x := by simp [Holds]

@[simp] theorem holds_cons (l : V × F₂) (rest : Equations V) (x : Witness V) :
    Holds (l :: rest) x ↔ x l.1 = l.2 ∧ Holds rest x := by
  simp [Holds]

@[simp] theorem holds_append (p q : Equations V) (x : Witness V) :
    Holds (p ++ q) x ↔ Holds p x ∧ Holds q x := by simp only [Holds, List.forall_mem_append]

structure Guarded (V : Type) where
  equations : Equations V
  anchor : V × F₂

def Guarded.forbidden (g : Guarded V) (x : Witness V) : F₂ := g.anchor.2 - x g.anchor.1

def Guarded.blocks (g : Guarded V) (x : Witness V) (bit : F₂) : Prop :=
  Holds g.equations x ∧ bit = g.forbidden x

def substituteAnchor (anchor : V × F₂) (eq : (F₂ × V) × F₂) : V × F₂ :=
  (eq.1.2 - eq.1.1 • anchor.1, eq.2 - eq.1.1 * anchor.2)

/-- The first equation involving the pivot supplies its forbidden value. -/
def splitPivot : Equations (F₂ × V) → Equations V ⊕ Guarded V
  | [] => .inl []
  | ((a, r), sign) :: rest =>
    if a = 0 then
      match splitPivot rest with
      | .inl e => .inl ((r, sign) :: e)
      | .inr g => .inr ⟨(r, sign) :: g.equations, g.anchor⟩
    else
      .inr ⟨rest.map (substituteAnchor (r, sign)), (r, sign)⟩

private theorem lift_apply (b : F₂) (x : Witness V) (row : F₂ × V) :
    lift b x row = row.1 * b + x row.2 := by
  simp [lift, LinearMap.coprod_apply, mul_comm]

private theorem holds_substituteAnchor (anchor : V × F₂) (rest : Equations (F₂ × V))
    (x : Witness V) :
    Holds rest (lift (anchor.2 - x anchor.1) x) ↔ Holds (rest.map (substituteAnchor anchor)) x := by
  unfold Holds
  simp only [List.forall_mem_map]
  refine forall_congr' fun eq => imp_congr_right fun _ => ?_
  simp only [lift_apply, substituteAnchor, map_sub, map_smul, smul_eq_mul]
  rw [show eq.1.1 * (anchor.2 - x anchor.1) + x eq.1.2 =
    x eq.1.2 - eq.1.1 * x anchor.1 + eq.1.1 * anchor.2 by ring]
  exact eq_sub_iff_add_eq.symm

def SplitBlocks (e : Equations V ⊕ Guarded V) (x : Witness V) (bit : F₂) : Prop :=
  match e with
  | .inl passive => Holds passive x
  | .inr active => active.blocks x bit

theorem splitPivot_exact (e : Equations (F₂ × V)) (x : Witness V) (bit : F₂) :
    Holds e (lift bit x) ↔ SplitBlocks (splitPivot e) x bit := by
  induction e with
  | nil => simp [splitPivot, SplitBlocks]
  | cons head rest ih =>
    obtain ⟨⟨a, row⟩, sign⟩ := head
    rcases bit_cases a with zero | one
    · subst a
      cases h : splitPivot rest <;>
        simp [splitPivot, h, SplitBlocks, Guarded.blocks, Guarded.forbidden, lift_apply,
          ih, and_assoc]
    · subst a
      rw [splitPivot, ite_eq_right (one_ne_zero : (1 : F₂) ≠ 0)]
      simp only [SplitBlocks, Guarded.blocks, Guarded.forbidden, holds_cons, lift_apply, one_mul]
      rw [← eq_sub_iff_add_eq]
      by_cases chosen : bit = sign - x row
      · simp only [chosen, true_and, and_true]
        exact holds_substituteAnchor (row, sign) rest x
      · simp [chosen]

theorem splitPivot_width (e : Equations (F₂ × V)) :
    match splitPivot e with
    | .inl passive => passive.length = e.length
    | .inr active => active.equations.length + 1 = e.length := by
  induction e with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨⟨a, row⟩, sign⟩ := head
    by_cases zero : a = 0
    · cases h : splitPivot rest <;> simp [splitPivot, zero, h] at ih ⊢ <;> omega
    · simp [splitPivot, zero]

private theorem difference_eq_one (b c : F₂) : b - c = 1 ↔ b ≠ c := by
  rcases bit_cases b with b₀ | b₁ <;> rcases bit_cases c with c₀ | c₁ <;>
    simp only [*] <;> decide

def resolve (left right : Guarded V) : Equations V :=
  (left.anchor.1 - right.anchor.1, left.anchor.2 - right.anchor.2 - 1) ::
    (left.equations ++ right.equations)

theorem resolve_exact (left right : Guarded V) (x : Witness V) :
    Holds (resolve left right) x ↔ Holds left.equations x ∧ Holds right.equations x ∧
      left.forbidden x ≠ right.forbidden x := by
  have different : x (left.anchor.1 - right.anchor.1) = left.anchor.2 - right.anchor.2 - 1 ↔
      left.forbidden x ≠ right.forbidden x := by
    rw [← difference_eq_one, Guarded.forbidden, Guarded.forbidden, map_sub]
    rw [show left.anchor.2 - x left.anchor.1 - (right.anchor.2 - x right.anchor.1) =
      left.anchor.2 - right.anchor.2 - (x left.anchor.1 - x right.anchor.1) by ring]
    constructor
    · intro equal
      rw [equal]
      ring
    · intro equal
      calc
        x left.anchor.1 - x right.anchor.1 =
            left.anchor.2 - right.anchor.2 -
              (left.anchor.2 - right.anchor.2 - (x left.anchor.1 - x right.anchor.1)) := by ring
        _ = left.anchor.2 - right.anchor.2 - 1 := by rw [equal]
  simp only [resolve, holds_cons, holds_append, different]
  tauto

omit [Module F₂ V] in
theorem resolve_width (left right : Guarded V) :
    (resolve left right).length =
      left.equations.length + right.equations.length + 1 := by
  simp [resolve]

theorem resolved_source_width (left right : Equations (F₂ × V)) (p q : Guarded V)
    (splitLeft : splitPivot left = .inr p) (splitRight : splitPivot right = .inr q) :
    (resolve p q).length + 1 = left.length + right.length := by
  have leftWidth := splitPivot_width left
  have rightWidth := splitPivot_width right
  rw [splitLeft] at leftWidth
  rw [splitRight] at rightWidth
  rw [resolve_width]
  omega

def pairConflicts : List (Guarded V) → List (Equations V)
  | [] => []
  | head :: tail => tail.map (resolve head) ++ pairConflicts tail

omit [Module F₂ V] in
theorem pairConflicts_length (active : List (Guarded V)) :
    (pairConflicts active).length = active.length.choose 2 := by
  induction active with
  | nil => rfl
  | cons head tail ih =>
    simp only [pairConflicts, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.choose_succ_succ, Nat.choose_one_right]

def Admits (f : List (Equations V)) (x : Witness V) : Prop := ∀ e ∈ f, ¬ Holds e x

theorem conflicts_iff_agreement (active : List (Guarded V)) (x : Witness V) :
    Admits (pairConflicts active) x ↔
      ∀ p ∈ active, ∀ q ∈ active, Holds p.equations x → Holds q.equations x →
        p.forbidden x = q.forbidden x := by
  induction active with
  | nil => simp [pairConflicts, Admits]
  | cons head tail ih =>
    have cons : Admits (pairConflicts (head :: tail)) x ↔
        (∀ q ∈ tail, Holds head.equations x → Holds q.equations x →
          head.forbidden x = q.forbidden x) ∧ Admits (pairConflicts tail) x := by
      unfold Admits
      simp only [pairConflicts, List.forall_mem_append, List.forall_mem_map, resolve_exact,
        not_and, not_not]
    rw [cons, ih]
    constructor
    · rintro ⟨cross, smaller⟩ p hp q hq hP hQ
      have casesP := List.mem_cons.mp hp
      have casesQ := List.mem_cons.mp hq
      rcases casesP with rfl | hp' <;> rcases casesQ with rfl | hq'
      · rfl
      · exact cross q hq' hP hQ
      · exact (cross p hp' hQ hP).symm
      · exact smaller p hp' q hq' hP hQ
    · intro agreement
      refine ⟨fun q hq => agreement head (by simp) q (List.mem_cons_of_mem _ hq), ?_⟩
      exact fun p hp q hq => agreement p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)

theorem agreement_iff_pivot (active : List (Guarded V)) (x : Witness V) :
    (∀ p ∈ active, ∀ q ∈ active, Holds p.equations x → Holds q.equations x →
      p.forbidden x = q.forbidden x) ↔ ∃ bit, ∀ g ∈ active, ¬ g.blocks x bit := by
  constructor
  · intro agree
    by_cases hit : ∃ g ∈ active, Holds g.equations x
    · obtain ⟨g, belongs, holds⟩ := hit
      refine ⟨g.forbidden x + 1, fun h member blocks => ?_⟩
      have equal := agree g belongs h member holds blocks.1
      exact one_ne_zero (add_left_cancel (blocks.2.trans (equal.symm.trans (add_zero _).symm)))
    · exact ⟨0, fun g member blocks => hit ⟨g, member, blocks.1⟩⟩
  · rintro ⟨bit, allowed⟩ p hp q hq hP hQ
    have left : bit ≠ p.forbidden x := fun eq => allowed p hp ⟨hP, eq⟩
    have right : bit ≠ q.forbidden x := fun eq => allowed q hq ⟨hQ, eq⟩
    have diffL := (difference_eq_one _ _).mpr left
    have diffR := (difference_eq_one _ _).mpr right
    exact sub_right_inj.mp (diffL.trans diffR.symm)

def passive (f : List (Equations (F₂ × V))) : List (Equations V) :=
  f.filterMap fun c => (splitPivot c).getLeft?

def active (f : List (Equations (F₂ × V))) : List (Guarded V) :=
  f.filterMap fun c => (splitPivot c).getRight?

def forgetBit (f : List (Equations (F₂ × V))) : List (Equations V) :=
  passive f ++ pairConflicts (active f)

private theorem admits_lift (f : List (Equations (F₂ × V))) (x : Witness V) (bit : F₂) :
    Admits f (lift bit x) ↔ Admits (passive f) x ∧ ∀ g ∈ active f, ¬ g.blocks x bit := by
  constructor
  · intro good
    constructor
    · intro p hp
      obtain ⟨equations, belongs, out⟩ := List.mem_filterMap.mp hp
      cases h : splitPivot equations with
      | inl eq =>
        simp [h] at out
        subst eq
        simpa [splitPivot_exact, h, SplitBlocks] using good equations belongs
      | inr g => simp [h] at out
    · intro g hg
      obtain ⟨equations, belongs, out⟩ := List.mem_filterMap.mp hg
      cases h : splitPivot equations with
      | inl p => simp [h] at out
      | inr outG =>
        simp [h] at out
        subst outG
        simpa [splitPivot_exact, h, SplitBlocks] using good equations belongs
  · rintro ⟨allPassive, allActive⟩ eq belongs
    rw [splitPivot_exact]
    cases h : splitPivot eq with
    | inl p =>
      exact allPassive p (List.mem_filterMap.mpr ⟨eq, belongs, by simp [h]⟩)
    | inr g =>
      exact allActive g (List.mem_filterMap.mpr ⟨eq, belongs, by simp [h]⟩)

/-- After the pivot is removed, every boundary witness extends precisely when
    it satisfies the surviving clauses and all pair conflicts. -/
theorem forgetBit_exact (f : List (Equations (F₂ × V))) (x : Witness V) :
    Admits (forgetBit f) x ↔ ∃ bit, Admits f (lift bit x) := by
  simp only [forgetBit, Admits, List.forall_mem_append]
  change Admits (passive f) x ∧ Admits (pairConflicts (active f)) x ↔
    ∃ bit, Admits f (lift bit x)
  simp only [conflicts_iff_agreement, agreement_iff_pivot, admits_lift]
  tauto

theorem forgetBit_length (f : List (Equations (F₂ × V))) :
    (forgetBit f).length = (passive f).length + (active f).length.choose 2 := by
  simp [forgetBit, pairConflicts_length]

theorem partition_length (f : List (Equations (F₂ × V))) :
    (passive f).length + (active f).length = f.length := by
  induction f with
  | nil => rfl
  | cons head tail ih =>
    cases h : splitPivot head <;>
      simp [passive, active, h] at ih ⊢ <;>
      omega

/-- At most three pivot-sensitive clauses guarantee that one elimination
    step does not increase the number of clauses, even before pruning. -/
theorem forgetBit_length_le_of_at_most_three (f : List (Equations (F₂ × V)))
    (cap : (active f).length ≤ 3) : (forgetBit f).length ≤ f.length := by
  let n := (active f).length
  have limited : n ≤ 3 := cap
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have pairBound : n.choose 2 ≤ n := by
    rcases casesN with h | h | h | h <;> rw [h] <;> decide
  rw [forgetBit_length, ← partition_length f]
  exact Nat.add_le_add_left pairBound _

def guardTest (x : Witness V) (g : Guarded V) : Bool :=
  g.equations.all fun row => decide (x row.1 = row.2)

@[simp] theorem guardTest_iff (x : Witness V) (g : Guarded V) :
    guardTest x g = true ↔ Holds g.equations x := by
  simp only [guardTest, Holds, List.all_eq_true, decide_eq_true_eq]

def chooseBit (x : Witness V) (guards : List (Guarded V)) : F₂ :=
  match guards.find? (guardTest x) with
  | none => 0
  | some g => g.forbidden x + 1

/-- A satisfying projected assignment lifts by avoiding the first firing guard.
    Feasibility ensures that every other firing guard forbids the same bit. -/
theorem chooseBit_exact (f : List (Equations (F₂ × V))) (x : Witness V) :
    Admits (forgetBit f) x ↔ Admits f (lift (chooseBit x (active f)) x) := by
  refine ⟨fun yes => ?_, fun yes => (forgetBit_exact f x).mpr ⟨_, yes⟩⟩
  have components : Admits (passive f) x ∧ Admits (pairConflicts (active f)) x := by
    simpa only [forgetBit, Admits, List.forall_mem_append] using yes
  have agrees := (conflicts_iff_agreement (active f) x).mp components.2
  refine (admits_lift f x _).mpr ⟨components.1, fun g member blocks => ?_⟩
  cases first : (active f).find? (guardTest x) with
  | none =>
    exact (List.find?_eq_none.mp first g member) ((guardTest_iff x g).mpr blocks.1)
  | some anchor =>
    have present := List.mem_of_find?_eq_some first
    have fires : Holds anchor.equations x := (guardTest_iff x anchor).mp (List.find?_some first)
    have same := agrees anchor present g member fires blocks.1
    have bit := blocks.2
    simp only [chooseBit, first, ← same] at bit
    exact one_ne_zero (add_left_cancel (bit.trans (add_zero _).symm))

/-- Discard conflict equations whose rejection is already covered by retained
    equations. This includes inconsistent systems and systems covered by one
    retained affine flat. -/
theorem prune_conflicts_exact (f : List (Equations (F₂ × V))) (kept : List (Equations V))
    (origin : ∀ e ∈ kept, e ∈ pairConflicts (active f))
    (cover : ∀ e ∈ pairConflicts (active f), ∀ x, Holds e x →
      ∃ d ∈ passive f ++ kept, Holds d x)
    (x : Witness V) :
    Admits (passive f ++ kept) x ↔ ∃ bit, Admits f (lift bit x) := by
  rw [← forgetBit_exact f x]
  constructor
  · intro good e member holds
    rcases List.mem_append.mp member with fromPassive | fromConflict
    · exact good e (List.mem_append_left _ fromPassive) holds
    · obtain ⟨d, present, rejection⟩ := cover e fromConflict x holds
      exact good d present rejection
  · intro good e member
    rcases List.mem_append.mp member with fromPassive | fromKept
    · exact good e (List.mem_append_left _ fromPassive)
    · exact good e (List.mem_append_right _ (origin e fromKept))

def complement (c : Equations V) : Clause V := c.map fun l => (l.1, 1 - l.2)

omit [AddCommGroup V] [Module F₂ V] in
private theorem complement_involutive (c : Clause V) : complement (complement c) = c := by
  simp [complement, List.map_map, Function.comp_def, sub_sub_cancel]

theorem admits_iff_satisfied (f : List (Equations V)) (x : Witness V) :
    Admits f x ↔ Satisfied (f.map complement) x := by
  classical
  unfold Admits Satisfied
  simp only [List.forall_mem_map]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  have opposite (a b : F₂) : a ≠ b ↔ a = 1 - b := by
    rcases bit_cases a with h | h <;> rcases bit_cases b with i | i <;>
      simp only [h, i] <;> decide
  constructor
  · intro rejects
    by_contra none
    apply rejects
    intro lit present
    by_contra different
    exact none ⟨(lit.1, 1 - lit.2), List.mem_map.mpr ⟨lit, present, rfl⟩,
      (opposite _ _).mp different⟩
  · rintro ⟨lit, belongs, equal⟩ holds
    obtain ⟨row, present, rfl⟩ := List.mem_map.mp belongs
    exact (opposite _ _).mpr equal (holds row present)

def forgetClauseBit (f : ClauseSet (F₂ × V)) : ClauseSet V :=
  (forgetBit (f.map complement)).map complement

theorem forgetClauseBit_exact (f : ClauseSet (F₂ × V)) (x : Witness V) :
    Satisfied (forgetClauseBit f) x ↔ ∃ bit, Satisfied f (lift bit x) := by
  rw [forgetClauseBit, ← admits_iff_satisfied, forgetBit_exact]
  apply exists_congr
  intro bit
  rw [admits_iff_satisfied, List.map_map]
  have inverse : (complement ∘ complement) = (@id (Clause (F₂ × V))) :=
    funext complement_involutive
  rw [inverse, List.map_id]

theorem forgetClauseBit_sat (f : ClauseSet (F₂ × V)) :
    (∃ full, Satisfied f full) ↔ ∃ x, Satisfied (forgetClauseBit f) x := by
  constructor
  · intro sat
    rcases (binary_split_exact f).mp sat with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨x, (forgetClauseBit_exact f x).mpr
        ⟨0, (project_preserves_exactly 0 f x).mp hx⟩⟩
    · exact ⟨x, (forgetClauseBit_exact f x).mpr
        ⟨1, (project_preserves_exactly 1 f x).mp hx⟩⟩
  · rintro ⟨x, yes⟩
    obtain ⟨bit, lifts⟩ := (forgetClauseBit_exact f x).mp yes
    exact ⟨lift bit x, lifts⟩

end AffineDecisionElimination

#print axioms AffineDecisionElimination.splitPivot_exact
#print axioms AffineDecisionElimination.splitPivot_width
#print axioms AffineDecisionElimination.resolve_exact
#print axioms AffineDecisionElimination.resolved_source_width
#print axioms AffineDecisionElimination.forgetBit_exact
#print axioms AffineDecisionElimination.forgetBit_length
#print axioms AffineDecisionElimination.forgetBit_length_le_of_at_most_three
#print axioms AffineDecisionElimination.chooseBit_exact
#print axioms AffineDecisionElimination.prune_conflicts_exact
#print axioms AffineDecisionElimination.admits_iff_satisfied
#print axioms AffineDecisionElimination.forgetClauseBit_exact
#print axioms AffineDecisionElimination.forgetClauseBit_sat
