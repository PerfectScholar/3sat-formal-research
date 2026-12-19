import ResidualKernelRup
import Mathlib.Data.Nat.Bitwise

/-! A checked pivot annotation lets one signed bitset verify a propagation step. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup

open KernelRup (Lit Row opposite TrueOn)

abbrev Mask := Nat

def coordinate (l : Lit) : Nat := 2 * l.1 + if l.2 then 1 else 0

theorem coordinate_injective : Function.Injective coordinate := by
  rintro ⟨v, s⟩ ⟨w, t⟩ equal
  cases s <;> cases t <;> simp [coordinate] at equal ⊢ <;> omega

def contains (m : Mask) (l : Lit) : Prop := m.testBit (coordinate l) = true

def setLit (m : Mask) (l : Lit) : Mask := m ||| (2 ^ coordinate l)

theorem contains_setLit {m : Mask} {p l : Lit} : contains (setLit m p) l ↔ contains m l ∨ l = p := by
  simp only [contains, setLit, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, coordinate_injective.eq_iff]
  exact or_congr Iff.rfl eq_comm

@[simp] theorem not_contains_zero (l : Lit) : ¬ contains 0 l := by simp [contains]

def ofRow : Row → Mask
  | [] => 0
  | l :: rest => setLit (ofRow rest) l

@[simp] theorem contains_ofRow {r : Row} {l : Lit} : contains (ofRow r) l ↔ l ∈ r := by
  induction r with
  | nil => simp [ofRow]
  | cons r rest ih => simp [ofRow, contains_setLit, ih, or_comm]

def contained (a b : Mask) : Bool := (a &&& b) == a

theorem contains_of_contained {a b : Mask} {l : Lit} (included : contained a b = true) (member : contains a l) :
    contains b l := by
  have same : a &&& b = a := beq_iff_eq.mp included
  have bit := congrArg (fun n : Nat => n.testBit (coordinate l)) same
  change a.testBit (coordinate l) = true at member
  change b.testBit (coordinate l) = true
  simpa only [Nat.testBit_land, member, Bool.true_and] using bit

def Holds (a : Nat → Bool) (m : Mask) : Prop := ∃ l, contains m l ∧ TrueOn a l

def Blocked (a : Nat → Bool) (m : Mask) : Prop := ∀ l, contains m l → ¬ TrueOn a l

@[simp] theorem holds_ofRow {a : Nat → Bool} {r : Row} : Holds a (ofRow r) ↔ KernelRup.Holds a r := by
  simp [Holds, KernelRup.Holds]

abbrev Hint := Mask × Lit

def verify (blocked : Mask) (conflict : Mask) : List Hint → Bool
  | [] => contained conflict blocked
  | (row, pivot) :: rest =>
    contained row (setLit blocked pivot) && verify (setLit blocked (opposite pivot)) conflict rest

theorem verify_false {a : Nat → Bool} {blocked conflict : Mask} {hints : List Hint}
    (checked : verify blocked conflict hints = true) (blockedOff : Blocked a blocked)
    (premises : ∀ h ∈ hints, Holds a h.1) (conflictOn : Holds a conflict) : False := by
  induction hints generalizing blocked with
  | nil =>
    obtain ⟨l, present, on⟩ := conflictOn
    exact blockedOff l (contains_of_contained checked present) on
  | cons hint rest ih =>
    obtain ⟨row, pivot⟩ := hint
    obtain ⟨included, next⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨l, present, on⟩ := premises (row, pivot) List.mem_cons_self
    have known : TrueOn a pivot := by
      rcases contains_setLit.mp (contains_of_contained included present) with old | isPivot
      · exact (blockedOff l old on).elim
      · exact isPivot ▸ on
    have newBlocked : Blocked a (setLit blocked (opposite pivot)) := by
      intro x hit
      rcases contains_setLit.mp hit with old | added
      · exact blockedOff x old
      · subst x
        intro contradicts
        have same : pivot.2 = !pivot.2 := known.symm.trans contradicts
        exact (by decide : ∀ b : Bool, b ≠ !b) _ same
    exact ih next newBlocked (fun h hh => premises h (List.mem_cons_of_mem _ hh))

theorem sound {a : Nat → Bool} {target conflict : Mask} {hints : List Hint}
    (checked : verify target conflict hints = true) (premises : ∀ h ∈ hints, Holds a h.1)
    (conflictOn : Holds a conflict) : Holds a target := by
  classical
  by_contra fails
  exact verify_false checked (fun l seen on => fails ⟨l, seen, on⟩) premises conflictOn

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup.sound
