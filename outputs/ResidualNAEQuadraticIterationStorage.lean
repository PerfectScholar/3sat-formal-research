import ResidualNAEQuadraticIterationBounds
import ResidualNAEQuadraticEnergyNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Iteration

open Cslib.Complexity Turing.MultiTapeTM

set_option maxHeartbeats 1500000

private def rowCap (n : Nat) : Nat := n + 16*n*(2*n+1)

private def factorCap (n : Nat) : Nat := 8 + 32*rowCap n*rowCap n

private def integerCap (n : Nat) : Nat := n + 2*n*factorCap n + 2

def storageCap (n : Nat) : Nat :=
  2*integerCap n + 1 + rowCap n*(2*(6*n+3+integerCap n)+1)

theorem storageCap_poly : PolyBounded (fun e : Energy => (encEnergy e).length)
    (fun e => storageCap (encEnergy e).length) := by
  have n : PolyBounded (fun e : Energy => (encEnergy e).length) (fun e => (encEnergy e).length) := .self
  have m := n.add (((PolyBounded.const 16).mul n).mul (((PolyBounded.const 2).mul n).add (.const 1)))
  have factor := (PolyBounded.const 8).add (((PolyBounded.const 32).mul m).mul m)
  have width := (n.add (((PolyBounded.const 2).mul n).mul factor)).add (.const 2)
  have row := ((((PolyBounded.const 6).mul n).add (.const 3)).add width)
  exact (((PolyBounded.const 2).mul width).add (.const 1)).add
    (m.mul (((PolyBounded.const 2).mul row).add (.const 1)))

private theorem input_width {e : Energy} {k : Int} (hit : k = e.1 ∨ ∃ r ∈ e.2, r.2 = k) :
    (encIntBin k).length ≤ (encEnergy e).length := by
  rcases hit with rfl | ⟨r,hr,rfl⟩
  · exact length_le_encPair_left .. 
  · exact (length_le_encPair_right encKey encIntBin r).trans
      ((SizedListEncoding.length_elem_le e.2 r hr : (encCoupling r).length ≤ (encList encCoupling e.2).length).trans
        (length_le_encPair_right ..))

private theorem name_width {e : Energy} {v : Nat} (used : v ∈ liveNames e.2) :
    (encNat v).length ≤ (encEnergy e).length := by
  obtain ⟨r,hr,loc⟩ := live_hit.mp used
  have keyWidth : (encKey r.1).length ≤ (encEnergy e).length :=
    (length_le_encPair_left encKey encIntBin r).trans
      ((SizedListEncoding.length_elem_le e.2 r hr : (encCoupling r).length ≤ (encList encCoupling e.2).length).trans
        (length_le_encPair_right ..))
  rcases loc with rfl | rfl
  · exact (length_le_encPair_left encNat encNat r.1).trans keyWidth
  · exact (length_le_encPair_right encNat encNat r.1).trans keyWidth

private theorem list_count (e : Energy) : e.2.length ≤ (encEnergy e).length :=
  (SizedListEncoding.length_le (encA := encCoupling) (encL := encList encCoupling) e.2).trans
    (length_le_encPair_right ..)

private theorem fuel_limit (e : Energy) : fuel e ≤ 2 * (encEnergy e).length := by
  have flat (es : List Coupling) : (es.flatMap (fun e => [e.1.1,e.1.2])).length = 2*es.length := by
    induction es with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.mul_succ]
  unfold fuel liveNames
  apply (List.eraseDups_sublist _).length_le.trans
  rw [flat]
  exact Nat.mul_le_mul_left _ (list_count e)

private theorem entry_limit (e : Energy) : entries e ≤ rowCap (encEnergy e).length := by
  let n := (encEnergy e).length
  have m : e.2.length ≤ n := list_count e
  have fuel' : fuel e ≤ 2*n := fuel_limit e
  unfold entries rowCap
  have scaled : 8*fuel e*(fuel e+1) ≤ 8*(2*n)*(2*n+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 fuel') (Nat.add_le_add_right fuel' 1)
  change e.2.length + 8*fuel e*(fuel e+1) ≤ n+16*n*(2*n+1)
  linarith only [scaled,m]

private theorem magnitude_input (e : Energy) : Magnitudes e (2^(encEnergy e).length) := by
  have size (k : Int) (h : (encIntBin k).length ≤ (encEnergy e).length) :
      k.natAbs ≤ 2^(encEnergy e).length := by
    rw [length_encIntBin] at h
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨size _ (input_width (Or.inl rfl)),fun r hr => size _ (input_width (Or.inr ⟨r,hr,rfl⟩))⟩

private theorem bounded_integer {e : Energy} {i : Nat} (hi : i ≤ fuel e) {k : Int}
    (hk : k.natAbs ≤ (8+32*entries e*entries e)^i * 2^(encEnergy e).length) :
    (encIntBin k).length ≤ integerCap (encEnergy e).length := by
  let n := (encEnergy e).length
  let d := factorCap n
  have times : 8+32*entries e*entries e ≤ d := by
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (entry_limit e)) (entry_limit e)) _
  have base : 8+32*entries e*entries e ≤ 2^d := times.trans Nat.lt_two_pow_self.le
  have cap : k.natAbs ≤ 2^(d*i+n) := by
    calc
      k.natAbs ≤ (8+32*entries e*entries e)^i * 2^n := hk
      _ ≤ (2^d)^i * 2^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left base _)
      _ = 2^(d*i+n) := by rw [pow_add,pow_mul]
  have index : d*i+n ≤ 2*n*d+n := by
    rw [Nat.mul_comm d i]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right d (hi.trans (fuel_limit e))) _
  have strict : k.natAbs < 2^(d*i+n+1) := by
    rw [pow_succ]
    have pos : 0 < 2^(d*i+n) := Nat.two_pow_pos _
    omega
  rw [length_encIntBin]
  have size := Nat.size_le.mpr strict
  change k.natAbs.size+1 ≤ n+2*n*d+2
  omega

theorem storage_reachable (e : Energy) (i : Nat) (hi : i ≤ fuel e) :
    (encEnergy (tick^[i] e)).length ≤ storageCap (encEnergy e).length := by
  let n := (encEnergy e).length
  let state := tick^[i] e
  obtain ⟨rows,mag⟩ := reachable_bounds e i _ hi (magnitude_input e)
  have target : (encIntBin state.1).length ≤ integerCap n := bounded_integer hi mag.1
  have count : state.2.length ≤ rowCap n := by
    apply rows.trans
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hi.trans (Nat.le_succ _))) _).trans
    exact entry_limit e
  have each (r : Coupling) (hr : r ∈ state.2) : (encCoupling r).length ≤ 6*n+3+integerCap n := by
    have input (v : Nat) (hv : v = r.1.1 ∨ v = r.1.2) : (encNat v).length ≤ n :=
      name_width (iterate_live e i (live_hit.mpr ⟨r,hr,hv⟩))
    have x := input r.1.1 (Or.inl rfl)
    have y := input r.1.2 (Or.inr rfl)
    have weight : (encIntBin r.2).length ≤ integerCap n := bounded_integer hi (mag.2 r hr)
    rw [encCoupling,length_encPair,encKey,length_encPair]
    omega
  have table := (length_encList_le encCoupling state.2 each).trans
    (Nat.mul_le_mul_right _ count)
  change (encPair encIntBin (encList encCoupling) state).length ≤ _
  rw [length_encPair,storageCap]
  change 2*(encIntBin state.1).length+1+(encList encCoupling state.2).length ≤
    2*integerCap n+1+rowCap n*(2*(6*n+3+integerCap n)+1)
  omega

#print axioms storageCap_poly
#print axioms storage_reachable

end CanonicalResidual.NAE.QuadraticStar.Batch.Iteration
