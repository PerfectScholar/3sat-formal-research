import ResidualLinearPacketSyndromeFanoMenus

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus

open Cslib Cslib.BitString
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

private def sumDirections (code : Nat) (ids : List Nat) : BitString 21 :=
  (ids.map fun i => if code.testBit i then ofList 21 (direction (i+2)) else 0).sum

private theorem direction_sums_reach (code : Nat) (ids : List Nat) :
    sumDirections code ids ∈ Closure.Algebra.choices 21
      (ids.map fun i => [zero,direction (i+2),direction ((i+1)%6+2)]) := by
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    cases bit : code.testBit a
    · refine ⟨zero,List.mem_cons_self,_,ih,?_⟩
      have z : ofList 21 zero = 0 := read_zero (target false)
      simp [z,sumDirections,bit]
    · refine ⟨direction (a+2),List.mem_cons_of_mem _ List.mem_cons_self,_,ih,?_⟩
      simp [sumDirections,bit]

private def baseColor (code v : Nat) : Bool :=
  if 2 ≤ v ∧ v ≤ 7 then code.testBit (v-2) else false

private def cutBit (code i : Nat) : Bool := edgeBit (baseColor code) (coordinates.getD i (0,0))

private theorem direction_read (code : Fin 64) (i : Fin 21) :
    sumDirections code.val (List.range 6) i = cutBit code.val i.val := by
  have checked : ∀ k : Fin 64, ∀ j : Fin 21,
      sumDirections k.val (List.range 6) j = cutBit k.val j.val := by decide +kernel
  exact checked code i

private def patterns : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

private def pairCheck : Bool :=
  (List.range 21).all fun i => (List.range 21).all fun j =>
    if i = j then true else patterns.all fun p => (List.range 64).any fun code =>
      (cutBit code i == p.1) && (cutBit code j == p.2)

private theorem pair_reachable (i j : Fin 21) (apart : i ≠ j) (a b : Bool) :
    ∃ c : Fin 64, cutBit c.val i.val = a ∧ cutBit c.val j.val = b := by
  have verified : pairCheck = true := by decide +kernel
  have selected := List.all_eq_true.mp (List.all_eq_true.mp verified i.val
    (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  rw [ite_eq_right (fun same => apart (Fin.ext same))] at selected
  have allowed : (a,b) ∈ patterns := by cases a <;> cases b <;> decide
  obtain ⟨k,hk,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp selected (a,b) allowed)
  have both := Bool.and_eq_true_iff.mp hit
  exact ⟨⟨k,List.mem_range.mp hk⟩,beq_iff_eq.mp both.1,beq_iff_eq.mp both.2⟩

private theorem exceptional_expected (flip : Bool) :
    MixedMatching.exceptional (PairClosure.asInstance (expected flip)) = exceptional := by
  cases flip <;> decide +kernel

private theorem xor_cancel (x y : Bool) : (x+y)+y=x := by cases x <;> cases y <;> rfl

theorem expected_pair_patterns (flip : Bool) (i j : Fin 21) (different : i ≠ j) (a b : Bool) :
    DemandPairs.possible (PairClosure.asInstance (expected flip),(i.val,j.val),(a,b)) = true := by
  let q := PairClosure.asInstance (expected flip)
  obtain ⟨code,h₀,h₁⟩ := pair_reachable i j different (a + (target flip).getD i.val false)
    (b + (target flip).getD j.val false)
  have reachable : sumDirections code.val (List.range 6) ∈
      Closure.Algebra.choices 21 (MixedMatching.exceptional q) := by
    rw [exceptional_expected]
    exact direction_sums_reach _ _
  apply (DemandPairs.possible_exact q i j a b).mpr
  refine ⟨sumDirections code.val (List.range 6),reachable,?_,?_⟩
  · change sumDirections code.val (List.range 6) i + (target flip).getD i.val false = a
    rw [direction_read,h₀,xor_cancel]
  · change sumDirections code.val (List.range 6) j + (target flip).getD j.val false = b
    rw [direction_read,h₁,xor_cancel]

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus
