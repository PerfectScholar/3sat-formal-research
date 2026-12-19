import Mathlib.Data.List.Basic

/-! Bounded frames give direct access by quotient and remainder. -/
namespace CanonicalResidual.FramedRows

def at? {α : Type} (width : Nat) (frames : List (List α)) (tail : List α) (id : Nat) : Option α :=
  ((frames ++ [tail])[id / width]?).bind fun rows => rows[id % width]?

theorem at?_eq_getElem? {α : Type} {width : Nat} (positive : 0 < width)
    {frames : List (List α)} (full : ∀ frame ∈ frames, frame.length = width)
    {tail : List α} (short : tail.length ≤ width) (id : Nat) :
    at? width frames tail id = (frames.flatten ++ tail)[id]? := by
  induction frames generalizing id with
  | nil =>
    by_cases small : id < width
    · simp [at?, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
    · have outside : tail.length ≤ id := by omega
      have positiveIndex : 0 < id / width := Nat.div_pos (by omega) positive
      cases equal : id / width with
      | zero => simp [equal] at positiveIndex
      | succ j =>
        simp [at?, equal, List.getElem?_eq_none (by omega : tail.length ≤ id)]
  | cons head rest ih =>
    have len := full head List.mem_cons_self
    have restFull : ∀ frame ∈ rest, frame.length = width :=
      fun frame h => full frame (List.mem_cons_of_mem _ h)
    by_cases small : id < width
    · rw [List.flatten_cons, List.append_assoc, List.getElem?_append_left (by omega : id < head.length)]
      simp [at?, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
    · let offset := id - width
      have whole : offset + width = id := by dsimp [offset]; omega
      have div : id / width = offset / width + 1 := by rw [← Nat.add_div_right offset positive, whole]
      have rem : id % width = offset % width := by rw [← Nat.add_mod_right offset width, whole]
      rw [List.flatten_cons, List.append_assoc, List.getElem?_append_right (by omega : head.length ≤ id), len]
      simpa [at?, div, rem, offset] using ih restFull offset

end CanonicalResidual.FramedRows

#print axioms CanonicalResidual.FramedRows.at?_eq_getElem?
