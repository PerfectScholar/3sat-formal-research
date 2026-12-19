import ResidualGuardSupportNetwork

namespace CanonicalResidual.GuardSupport

open Cslib.Logic.PL

def flip (l : Literal V) : Literal V := (l.1, !l.2)

inductive UnitDerives (f : CNF V) (assumptions : Literal V → Prop) : Literal V → Prop
  | initial {l} : assumptions l → UnitDerives f assumptions l
  | clause {l c} : c ∈ f → l ∈ c →
      (∀ j ∈ c, j ≠ l → UnitDerives f assumptions (flip j)) → UnitDerives f assumptions l

theorem UnitDerives.sound {f : CNF V} {assumptions : Literal V → Prop} {a : V → Bool}
    (model : f.eval a = true) (agrees : ∀ l, assumptions l → l.eval a = true)
    {l : Literal V} (derived : UnitDerives f assumptions l) : l.eval a = true := by
  induction derived with
  | initial h => exact agrees _ h
  | @clause l c used _ _ ih =>
    obtain ⟨j, seen, value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c used)
    by_cases same : j = l
    · subst j
      simpa [Literal.eval] using value
    · have signs : j.2 = !j.2 := by
        have below : a j.1 = !j.2 := by simpa [Literal.eval, flip] using ih j seen same
        exact value.symm.trans below
      exact ((by decide : ∀ b : Bool, b ≠ !b) _ signs).elim

def PinAssumptions (s : Finset α) (l : Literal (Wire α)) : Prop := ∃ p ∈ s, l = (pin p, true)

def UnitConflict (rows : List (List α)) (s : Finset α) : Prop :=
  UnitDerives (network rows) (PinAssumptions s) (carry rows.length, true) ∧
  UnitDerives (network rows) (PinAssumptions s) (carry rows.length, false)

private theorem gate_in_network (rows : List (List α)) (i : Nat) (h : i < rows.length) :
    gateRows rows[i] i ⊆ network rows := by
  intro c used
  have located := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h)
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(rows[i], i), located, used⟩)

theorem covers_unitConflict {rows : List (List α)} {s : Finset α} (covered : Covers rows s) :
    UnitConflict rows s := by
  have force (i : Nat) (bound : i ≤ rows.length) :
      UnitDerives (network rows) (PinAssumptions s) (carry i, true) := by
    induction i with
    | zero =>
      apply UnitDerives.clause (c := [(carry 0, true)])
      · simp [network]
      · simp
      · simp
    | succ i ih =>
      have h : i < rows.length := Nat.lt_of_succ_le bound
      obtain ⟨p, inRow, seeded⟩ := covered rows[i] (List.getElem_mem h)
      have trigger : UnitDerives (network rows) (PinAssumptions s) (ready i, true) := by
        apply UnitDerives.clause (c := [(pin p, false), (ready i, true)])
        · exact gate_in_network rows i h (List.mem_append_left _ (List.mem_map_of_mem inRow))
        · simp
        · intro q appears different
          have possibilities : q = (pin p, false) ∨ q = (ready i, true) := by simpa using appears
          rcases possibilities with rfl | eq
          · exact UnitDerives.initial ⟨p, seeded, rfl⟩
          · exact (different eq).elim
      apply UnitDerives.clause (c := [(ready i, false), (carry i, false), (carry (i+1), true)])
      · exact gate_in_network rows i h (List.mem_append_right _ (by simp))
      · simp
      · intro q appears different
        have possibilities : q = (ready i, false) ∨ q = (carry i, false) ∨ q = (carry (i+1), true) := by
          simpa using appears
        rcases possibilities with rfl | rfl | eq
        · exact trigger
        · exact ih h.le
        · exact (different eq).elim
  refine ⟨force _ le_rfl, ?_⟩
  apply UnitDerives.clause (c := [(carry rows.length, false)])
  · simp [network]
  · simp
  · simp

theorem unitConflict_exact {α : Type} [DecidableEq α] (rows : List (List α)) (s : Finset α) :
    UnitConflict rows s ↔ ForcesConflict rows s := by
  refine ⟨?_, fun h => covers_unitConflict ((forcesConflict_iff_covers ..).mp h)⟩
  rintro ⟨pos, neg⟩ ⟨a, model, seeded⟩
  have agrees (l : Literal (Wire α)) (hit : PinAssumptions s l) : l.eval a = true := by
    obtain ⟨p, marked, rfl⟩ := hit
    simpa [Literal.eval] using seeded p marked
  have up : a (carry rows.length) = true := by simpa [Literal.eval] using pos.sound model agrees
  have down : a (carry rows.length) = false := by simpa [Literal.eval] using neg.sound model agrees
  rw [up] at down
  contradiction

end CanonicalResidual.GuardSupport

#print axioms CanonicalResidual.GuardSupport.unitConflict_exact
