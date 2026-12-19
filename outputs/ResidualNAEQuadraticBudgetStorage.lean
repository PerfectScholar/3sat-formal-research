import ResidualNAEQuadraticBudgetClosure
import ResidualNAEQuadraticEnergyNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Budget

open Cslib.Complexity Turing.MultiTapeTM
open Iteration (live_hit)

set_option maxHeartbeats 1600000

def capWithSlack (k n : Nat) : Nat := 4*n+(8+2*k) + n*(16*n+(13+2*k))

def cap (n : Nat) : Nat := capWithSlack 0 n

theorem cap_with_slack_poly (k : Nat) : PolyBounded (fun e : Energy => (encEnergy e).length)
    (fun e => capWithSlack k (encEnergy e).length) := by
  have n : PolyBounded (fun e : Energy => (encEnergy e).length) (fun e => (encEnergy e).length) := .self
  exact (((PolyBounded.const 4).mul n).add (.const (8+2*k))).add
    (n.mul (((PolyBounded.const 16).mul n).add (.const (13+2*k))))

theorem cap_poly : PolyBounded (fun e : Energy => (encEnergy e).length)
    (fun e => cap (encEnergy e).length) := cap_with_slack_poly 0

private theorem coupling_width {e : Energy} {r : Coupling} (h : r ∈ e.2) :
    (encCoupling r).length ≤ (encEnergy e).length :=
  (SizedListEncoding.length_elem_le e.2 r h :
    (encCoupling r).length ≤ (encList encCoupling e.2).length).trans (length_le_encPair_right ..)

private theorem list_count (e : Energy) : e.2.length ≤ (encEnergy e).length :=
  (SizedListEncoding.length_le (encA := encCoupling) (encL := encList encCoupling) e.2).trans
    (length_le_encPair_right ..)

private theorem name_width {e : Energy} {v : Nat} (used : v ∈ liveNames e.2) :
    (encNat v).length ≤ (encEnergy e).length := by
  obtain ⟨r,hr,loc⟩ := live_hit.mp used
  have keyWidth := (length_le_encPair_left encKey encIntBin r).trans (coupling_width hr)
  rcases loc with rfl | rfl
  · exact (length_le_encPair_left encNat encNat r.1).trans keyWidth
  · exact (length_le_encPair_right encNat encNat r.1).trans keyWidth

private theorem mag (k : Int) {n : Nat} (h : (encIntBin k).length ≤ n) : k.natAbs ≤ 2^n := by
  rw [length_encIntBin] at h
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (m : Nat)
    (h : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have h₁ := h _ List.mem_cons_self
    have h₂ := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    omega

private theorem mass_input (e : Energy) : mass e ≤ 2^(2*(encEnergy e).length+1) := by
  let n := (encEnergy e).length
  have tail : edgeMass e.2 ≤ n * 2^n := by
    exact (sum_bound e.2 _ _ (fun r hr =>
      mag r.2 ((length_le_encPair_right encKey encIntBin r).trans (coupling_width hr)))).trans
        (Nat.mul_le_mul_right _ (list_count e))
  have head : e.1.natAbs ≤ 2^n := mag e.1 (length_le_encPair_left ..)
  calc
    mass e ≤ 2^n + n*2^n := Nat.add_le_add head tail
    _ = (n+1)*2^n := by ring
    _ ≤ 2^(n+1)*2^n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(2*n+1) := by rw [← pow_add]; congr 1; omega

private theorem magnitude_edge {e : Energy} {r : Coupling} (h : r ∈ e.2) : r.2.natAbs ≤ mass e := by
  have single (es : List Coupling) (hr : r ∈ es) : r.2.natAbs ≤ edgeMass es := by
    induction es with
    | nil => cases hr
    | cons x xs ih =>
      rcases List.mem_cons.mp hr with rfl | rest
      · simp [edgeMass]
      · change r.2.natAbs ≤ x.2.natAbs + edgeMass xs
        exact (ih rest).trans (Nat.le_add_left ..)
  exact (single e.2 h).trans (Nat.le_add_left ..)

private theorem encoded_weight (z : Int) (n k : Nat) (h : z.natAbs ≤ 2^(2*n+1+k)) :
    (encIntBin z).length ≤ 2*n+3+k := by
  rw [length_encIntBin]
  have strict : z.natAbs < 2^(2*n+2+k) := by
    apply h.trans_lt
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have size := Nat.size_le.mpr strict
  omega

theorem storage_bound_with_slack {e r : Energy} {k : Nat} (sizeMass : mass r ≤ 2^k * mass e) (short : r.2.length ≤ e.2.length)
    (names : liveNames r.2 ⊆ liveNames e.2) :
    (encOption encEnergy (some r)).length ≤ capWithSlack k (encEnergy e).length := by
  let n := (encEnergy e).length
  have max : mass r ≤ 2^(2*n+1+k) := by
    rw [pow_add,Nat.mul_comm]
    exact sizeMass.trans (Nat.mul_le_mul_left _ (mass_input e))
  have head : (encIntBin r.1).length ≤ 2*n+3+k :=
    encoded_weight r.1 _ _ ((Nat.le_add_right .. : r.1.natAbs ≤ mass r).trans max)
  have each (p : Coupling) (hp : p ∈ r.2) : (encCoupling p).length ≤ 8*n+6+k := by
    have left := name_width (names (live_hit.mpr ⟨p,hp,Or.inl rfl⟩))
    have right := name_width (names (live_hit.mpr ⟨p,hp,Or.inr rfl⟩))
    have weight := encoded_weight p.2 _ _ ((magnitude_edge hp).trans max)
    rw [encCoupling,length_encPair,encKey,length_encPair]
    change 2*(2*(encNat p.1.1).length+1+(encNat p.1.2).length)+1+(encIntBin p.2).length ≤ 8*n+6+k
    omega
  have table : (encList encCoupling r.2).length ≤ n*(16*n+(13+2*k)) := by
    have bound : (encList encCoupling r.2).length ≤ n*(2*(8*n+6+k)+1) :=
      (length_encList_le encCoupling r.2 each).trans
        (Nat.mul_le_mul_right _ (short.trans (list_count e)))
    have width : 2*(8*n+6+k)+1 = 16*n+(13+2*k) := by omega
    rw [width] at bound
    exact bound
  rw [encOption_some,List.length_cons,encEnergy,length_encPair,capWithSlack]
  change 2*(encIntBin r.1).length+1+(encList encCoupling r.2).length+1 ≤
    4*n+(8+2*k)+n*(16*n+(13+2*k))
  omega

theorem storage_bound {e r : Energy} (sizeMass : mass r ≤ mass e) (short : r.2.length ≤ e.2.length)
    (names : liveNames r.2 ⊆ liveNames e.2) :
    (encOption encEnergy (some r)).length ≤ cap (encEnergy e).length :=
  storage_bound_with_slack (k := 0) (by simpa only [pow_zero,one_mul] using sizeMass) short names

theorem storage_all (e : Energy) (i : Nat) :
    (encOption encEnergy (sweep^[i] (some (normalize e)))).length ≤ cap (encEnergy e).length := by
  cases h : sweep^[i] (some (normalize e)) with
  | none => simp [encOption_none]
  | some r =>
    obtain ⟨sizeMass,short,names⟩ := sweep_resources e i h
    exact storage_bound sizeMass short names

#print axioms cap_poly
#print axioms storage_all
#print axioms storage_bound
#print axioms cap_with_slack_poly
#print axioms storage_bound_with_slack

end CanonicalResidual.NAE.QuadraticStar.Batch.Budget
