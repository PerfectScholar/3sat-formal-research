import ResidualGuardedParityStreams

/-! Changing the order can turn a constant-width equality summary into an exponential one. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.OrderLower

open Cofactor (Assignment)

abbrev Word (n : Nat) := Fin n → Bool

def leftName {n : Nat} (i : Fin n) : Nat := 2 * i.val
def rightName {n : Nat} (i : Fin n) : Nat := 2 * i.val + 1

def word {n : Nat} (x y : Word n) : Assignment := fun v =>
  if h : v/2 < n then
    if v%2 = 0 then x ⟨v/2,h⟩ else y ⟨v/2,h⟩
  else false

@[simp] theorem word_left {n : Nat} (x y : Word n) (i : Fin n) : word x y (leftName i) = x i := by
  have quotient : leftName i / 2 = i.val := by unfold leftName; omega
  have residue : leftName i % 2 = 0 := by unfold leftName; omega
  simp [word,quotient,residue,i.isLt]

@[simp] theorem word_right {n : Nat} (x y : Word n) (i : Fin n) : word x y (rightName i) = y i := by
  have quotient : rightName i / 2 = i.val := by unfold rightName; omega
  have residue : rightName i % 2 = 1 := by unfold rightName; omega
  simp [word,quotient,residue,i.isLt]

def comparePair {n : Nat} (i : Fin n) : Program :=
  [(leftName i,true,false,false),(rightName i,true,true,false)]

def interleaved (n : Nat) : Program := (List.finRange n).flatMap comparePair

theorem interleaved_length (n : Nat) : (interleaved n).length = 2*n := by
  have size (xs : List (Fin n)) : (xs.flatMap comparePair).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.length_append,comparePair,List.length_cons,List.length_nil,ih]
      omega
  rw [interleaved,size,List.length_finRange]

private theorem blocks_exact {n : Nat} (is : List (Fin n)) (a : Assignment) (s : State) :
    (run (is.flatMap comparePair) a s).1 = true ↔
      s.1 = true ∧ ∀ i ∈ is, a (leftName i) = a (rightName i) := by
  induction is generalizing s with
  | nil => simp [run]
  | cons i rest ih =>
    simp only [List.flatMap_cons,run,List.foldl_append]
    change (run (rest.flatMap comparePair) a (s.1 && (a (leftName i) == a (rightName i)),a (leftName i))).1 = true ↔ _
    rw [ih,Bool.and_eq_true,List.forall_mem_cons,and_assoc]
    simp

theorem interleaved_exact {n : Nat} (x y : Word n) : evaluate (interleaved n) (word x y) = true ↔ x = y := by
  unfold evaluate interleaved
  rw [blocks_exact]
  simp [start,funext_iff]

def groupedOrder (n : Nat) : List Nat :=
  (List.finRange n).map leftName ++ (List.finRange n).map rightName

theorem grouped_width {n : Nat} {S : Type} [Finite S] (initial : S)
    (step : Nat → S → Bool → S) (accept : S → Bool)
    (exactOn : ∀ x y : Word n, accept ((groupedOrder n).foldl
      (fun s v => step v s (word x y v)) initial) = true ↔ x = y) :
    2 ^ n ≤ Nat.card S := by
  let middle (x : Word n) := (List.finRange n).foldl (fun s i => step (leftName i) s (x i)) initial
  let finish (s : S) (y : Word n) :=
    accept ((List.finRange n).foldl (fun cur i => step (rightName i) cur (y i)) s)
  have exactFinish (x y : Word n) : finish (middle x) y = true ↔ x = y := by
    simpa only [groupedOrder,List.foldl_append,List.foldl_map,Function.comp_def,word_left,word_right,
      middle,finish] using exactOn x y
  have injective : Function.Injective middle := by
    intro x y eq
    have yes := (exactFinish x x).mpr rfl
    rw [eq] at yes
    exact ((exactFinish y x).mp yes).symm
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun] using Nat.card_le_card_of_injective middle injective

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.OrderLower

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.OrderLower.interleaved_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.OrderLower.grouped_width
