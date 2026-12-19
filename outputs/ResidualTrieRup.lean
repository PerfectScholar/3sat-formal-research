import ResidualPivotRupChunks
import Mathlib.Data.Nat.Bits

/-! RUP over globally numbered clause literals with a binary trie for falsified literals. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

open KernelRup (Lit Row Holds TrueOn opposite)

inductive Trie where
  | empty
  | node (terminal : Bool) (left right : Trie)

private def Trie.terminal : Trie → Bool
  | .empty => false
  | .node marked _ _ => marked

private def Trie.left : Trie → Trie
  | .empty => .empty
  | .node _ child _ => child

private def Trie.right : Trie → Trie
  | .empty => .empty
  | .node _ _ child => child

def Trie.get : List Bool → Trie → Bool
  | [], tree => tree.terminal
  | false :: rest, tree => get rest tree.left
  | true :: rest, tree => get rest tree.right

def Trie.insert : List Bool → Trie → Trie
  | [], tree => .node true tree.left tree.right
  | false :: rest, tree => .node tree.terminal (insert rest tree.left) tree.right
  | true :: rest, tree => .node tree.terminal tree.left (insert rest tree.right)

private theorem get_empty (word : List Bool) : Trie.get word .empty = false := by
  induction word with
  | nil => rfl
  | cons b rest ih => cases b <;> exact ih

private theorem get_insert (tree : Trie) (key word : List Bool) :
    Trie.get word (Trie.insert key tree) = (Trie.get word tree || decide (word = key)) := by
  induction key generalizing tree word with
  | nil =>
    cases word with
    | nil => simp [Trie.get, Trie.insert, Trie.terminal]
    | cons b tail => cases b <;> simp [Trie.get, Trie.insert, Trie.left, Trie.right]
  | cons b rest ih =>
    cases word with
    | nil => cases b <;> simp [Trie.get, Trie.insert, Trie.terminal]
    | cons c tail =>
      cases b <;> cases c <;> simp [Trie.get, Trie.insert, Trie.left, Trie.right, ih]

private theorem bits_injective : Function.Injective Nat.bits := by
  have decode (n : Nat) : n.bits.foldr Nat.bit 0 = n := by
    induction n using Nat.binaryRec' with
    | zero => simp
    | bit b v hc prior => simp [Nat.bits_append_bit v b hc, prior]
  intro x y equal
  simpa only [decode] using congrArg (fun bits => bits.foldr Nat.bit 0) equal

def key (l : Lit) : List Bool := (PivotRup.coordinate l).bits

private theorem key_injective : Function.Injective key := fun _ _ equal =>
  PivotRup.coordinate_injective (bits_injective equal)

def blockedAt (tree : Trie) (l : Lit) : Bool := Trie.get (key l) tree

def block (tree : Trie) (l : Lit) : Trie := Trie.insert (key l) tree

theorem blockedAt_block {tree : Trie} {p l : Lit} :
    blockedAt (block tree p) l = true ↔ blockedAt tree l = true ∨ l = p := by
  simp only [blockedAt, block, get_insert, Bool.or_eq_true, decide_eq_true_eq, key_injective.eq_iff]

def initial : Row → Trie
  | [] => .empty
  | l :: rest => block (initial rest) l

@[simp] theorem initial_blocks {row : Row} {l : Lit} : blockedAt (initial row) l = true ↔ l ∈ row := by
  induction row with
  | nil => simp [initial, blockedAt, get_empty]
  | cons head tail ih => simp [initial, blockedAt_block, ih, or_comm]

def verify (facts : Trie) (conflict : Row) : List (Row × Lit) → Bool
  | [] => conflict.all (blockedAt facts)
  | (row, pivot) :: later =>
    (row.all fun l => l == pivot || blockedAt facts l) &&
      verify (block facts (opposite pivot)) conflict later

def Blocked (a : Nat → Bool) (facts : Trie) : Prop := ∀ l, blockedAt facts l = true → ¬ TrueOn a l

theorem verify_false {a : Nat → Bool} {facts : Trie} {conflict : Row} {hints : List (Row × Lit)}
    (checked : verify facts conflict hints = true) (factsOff : Blocked a facts)
    (premises : ∀ h ∈ hints, Holds a h.1) (conflictOn : Holds a conflict) : False := by
  induction hints generalizing facts with
  | nil =>
    obtain ⟨l, inConflict, on⟩ := conflictOn
    exact factsOff l (List.all_eq_true.mp checked l inConflict) on
  | cons head rest ih =>
    obtain ⟨row, pivot⟩ := head
    obtain ⟨rowPass, later⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨l, listed, on⟩ := premises (row, pivot) List.mem_cons_self
    have chosen : TrueOn a pivot := by
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp rowPass l listed) with equal | off
      · exact (beq_iff_eq.mp equal) ▸ on
      · exact (factsOff l off on).elim
    have updated : Blocked a (block facts (opposite pivot)) := by
      intro p present
      rcases blockedAt_block.mp present with prev | changed
      · exact factsOff p prev
      · subst p
        intro off
        have clash : pivot.2 = !pivot.2 := chosen.symm.trans off
        exact (by decide : ∀ b : Bool, b ≠ !b) _ clash
    exact ih later updated (fun h seen => premises h (List.mem_cons_of_mem _ seen))

theorem sound {a : Nat → Bool} {target conflict : Row} {hints : List (Row × Lit)}
    (checked : verify (initial target) conflict hints = true) (premises : ∀ h ∈ hints, Holds a h.1)
    (conflictOn : Holds a conflict) : Holds a target := by
  classical
  by_contra rejected
  exact verify_false checked (fun l seen on => rejected ⟨l, initial_blocks.mp seen, on⟩) premises conflictOn

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup.sound
