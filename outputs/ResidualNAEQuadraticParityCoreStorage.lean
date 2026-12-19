import ResidualNAEQuadraticParityCore
import ResidualNAEQuadraticEnergyNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore

open Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)

set_option maxHeartbeats 1700000

abbrev encPin := encPair encKey encBool
abbrev encPins := encList encPin
abbrev encCapacity := encPair encPin encNat
abbrev encCapacities := encList encCapacity
abbrev encAccount := encPair encNat encCapacities

theorem list_encoding_le {α : Type} (enc : α ↪ List Bool) {xs ys : List α} (h : List.Sublist xs ys) :
    (encList enc xs).length ≤ (encList enc ys).length := by
  rw [length_encList,length_encList]
  exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem nat_encoding_le {a b : Nat} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [length_encNat_eq_size,length_encNat_eq_size]
  exact Nat.size_le_size h

private theorem debit_encoding_le (ps : List Pin) (charge : Nat) (r : Capacity) :
    (encCapacity (debit ps charge r)).length ≤ (encCapacity r).length := by
  have le : (debit ps charge r).2 ≤ r.2 := by unfold debit; split <;> omega
  have len := nat_encoding_le le
  calc
    (encCapacity (debit ps charge r)).length =
        2*(encPin r.1).length+1+(encNat (debit ps charge r).2).length := length_encPair ..
    _ ≤ 2*(encPin r.1).length+1+(encNat r.2).length := by omega
    _ = (encCapacity r).length := (length_encPair ..).symm

private theorem reduce_encoding_le (ps : List Pin) (charge : Nat) (cs : Capacities) :
    (encCapacities (reduce cs ps charge)).length ≤ (encCapacities cs).length := by
  apply (list_encoding_le encCapacity List.filter_sublist).trans
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    rw [List.map_cons,length_encList,length_encList]
    simp only [List.map_cons,List.sum_cons]
    rw [← length_encList,← length_encList]
    have smaller := debit_encoding_le ps charge r
    change (encList encCapacity (cs.map (debit ps charge))).length ≤ (encList encCapacity cs).length at ih
    omega

theorem tick_encoding_le (s : Account) :
    (encCapacities (tick s).2).length ≤ (encCapacities s.2).length := by
  cases h : XORSAT.solve (equations (s.2.map Prod.fst))
  · simpa only [tick,h,Bool.false_eq_true,ite_false] using
      reduce_encoding_le (core (s.2.map Prod.fst)) (pay s.2 (core (s.2.map Prod.fst))) s.2
  · simp [tick,h]

def storageCap (n : Nat) : Nat := 5*n+7

theorem storage_poly : PolyBounded (fun cs : Capacities => (encCapacities cs).length)
    (fun cs => storageCap (encCapacities cs).length) := by
  have n : PolyBounded (fun cs : Capacities => (encCapacities cs).length)
      (fun cs => (encCapacities cs).length) := .self
  exact ((PolyBounded.const 5).mul n).add (.const 7)

private theorem initial_mass (cs : Capacities) : (cs.map Prod.snd).sum ≤ 2^(2*(encCapacities cs).length+1) := by
  let n := (encCapacities cs).length
  have records : cs.length ≤ n :=
    SizedListEncoding.length_le (encA := encCapacity) (encL := encCapacities) cs
  have widths (r : Capacity) (h : r ∈ cs) : r.2 ≤ 2^n := by
    have item : (encCapacity r).length ≤ n := SizedListEncoding.length_elem_le cs r h
    have bits := (length_le_encPair_right encPin encNat r).trans item
    rw [length_encNat_eq_size] at bits
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) bits)
  have sum_le (xs : Capacities) (every : ∀ r ∈ xs, r.2 ≤ 2^n) :
      (xs.map Prod.snd).sum ≤ xs.length*2^n := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have head := every r List.mem_cons_self
      have tail := ih (fun r hr => every r (List.mem_cons_of_mem _ hr))
      omega
  calc
    (cs.map Prod.snd).sum ≤ cs.length*2^n := sum_le cs widths
    _ ≤ n*2^n := Nat.mul_le_mul_right _ records
    _ ≤ 2^(n+1)*2^n :=
      Nat.mul_le_mul_right _ ((Nat.le_succ n).trans Nat.lt_two_pow_self.le)
    _ = 2^(2*n+1) := by rw [← pow_add]; congr 1; omega

theorem storage_reachable (cs : Capacities) (i : Nat) :
    (encAccount (tick^[i] (0,cs))).length ≤ storageCap (encCapacities cs).length := by
  let s := tick^[i] (0,cs)
  let n := (encCapacities cs).length
  have preserved (j : Nat) :
      (encCapacities (tick^[j] (0,cs)).2).length ≤ n ∧
        (tick^[j] (0,cs)).1 + (((tick^[j] (0,cs)).2).map Prod.snd).sum ≤ (cs.map Prod.snd).sum := by
    induction j with
    | zero => simp [n]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(tick_encoding_le _).trans ih.1,(tick_total _).trans ih.2⟩
  have ⟨rows,total⟩ := preserved i
  have sameRows : (encCapacities s.2).length ≤ n := rows
  have bound : s.1 ≤ 2^(2*n+1) := (Nat.le_add_right ..).trans (total.trans (initial_mass cs))
  have strict : s.1 < 2^(2*n+2) := bound.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have width := Nat.size_le.mpr strict
  change (encAccount s).length ≤ storageCap n
  rw [length_encPair,length_encNat_eq_size,storageCap]
  change 2*s.1.size+1+(encCapacities s.2).length ≤ 5*n+7
  omega

#print axioms storage_poly
#print axioms storage_reachable

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore
