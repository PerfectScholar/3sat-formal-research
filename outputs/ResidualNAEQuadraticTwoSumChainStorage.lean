import ResidualNAEQuadraticTwoSumChainProfile
import ResidualNAEQuadraticTwoSumStorage
import ResidualNAEQuadraticCliqueSymmetricPairJointTransformNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

open Cslib Turing.MultiTapeTM
open TernaryProfile (Spin)

set_option maxHeartbeats 850000

abbrev spinCode := ExceptionSet.Joint.encSpin
abbrev siteCode := encPair encBool (encPair encIntBin encIntBin)
abbrev sitesCode := encList siteCode
abbrev stateCode := encPair encCoord spinCode
abbrev statesCode := encList stateCode
abbrev cellCode := encPair stateCode (encOption encIntBin)
abbrev profileCode := encList cellCode
abbrev batchCode := encPair (encPair statesCode sitesCode) spinCode

def storageCap (n : Nat) : Nat := (n+1)*(2*(4*n+40)+1)

private theorem run_magnitude {ps : List Site} {tail : Spin} {u : State} {v : Int}
    (h : Run tail ps u v) {b : Nat}
    (each : ∀ p ∈ ps, ∀ s t : Spin, (localCost p s t).natAbs ≤ b) :
    v.natAbs ≤ ps.length*b := by
  induction h with
  | nil => simp
  | @cons p ps u v s h ih =>
    have first := each p List.mem_cons_self s u.2
    have rest := ih (fun q hq => each q (List.mem_cons_of_mem _ hq))
    have sum := Int.natAbs_add_le (localCost p s u.2) v
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega

private theorem magnitude {v : Int} {n : Nat} (h : (encIntBin v).length ≤ n) : v.natAbs ≤ 2^n := by
  rw [length_encIntBin] at h
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem local_magnitude {p : Site} {n : Nat}
    (ha : p.2.1.natAbs ≤ 2^n) (hb : p.2.2.natAbs ≤ 2^n) (s t : Spin) :
    (localCost p s t).natAbs ≤ 2^(n+1) := by
  have hs : (TernaryProfile.signed s).natAbs ≤ 1 := by
    fin_cases s <;> norm_num [TernaryProfile.signed]
  have ht : (TernaryProfile.signed t).natAbs ≤ 1 := by
    fin_cases t <;> norm_num [TernaryProfile.signed]
  unfold localCost
  exact (Int.natAbs_add_le _ _).trans (by
    simp only [Int.natAbs_mul,pow_succ,pow_zero,one_mul]
    have first := Nat.mul_le_mul ha (Nat.mul_le_mul hs hs)
    have second := Nat.mul_le_mul (Nat.mul_le_mul hb hs) ht
    simp only [mul_one] at first second
    omega)

theorem table_storage (ks : List State) {ps : List Site} (whole : List Site) (tail : Spin)
    (subset : ps ⊆ whole) (count : ps.length ≤ whole.length) :
    (profileCode (table ks ps tail)).length ≤ storageCap (batchCode ((ks,whole),tail)).length := by
  let n := (batchCode ((ks,whole),tail)).length
  have pair := length_le_encPair_left (encPair statesCode sitesCode) spinCode ((ks,whole),tail)
  have l₁ : (statesCode ks).length ≤ n := (length_le_encPair_left statesCode sitesCode (ks,whole)).trans pair
  have l₂ : (sitesCode whole).length ≤ n := (length_le_encPair_right statesCode sitesCode (ks,whole)).trans pair
  have keysCount : ks.length ≤ n := (SizedListEncoding.length_le (encA := stateCode) ks).trans l₁
  have sitesCount : ps.length ≤ n := count.trans ((SizedListEncoding.length_le (encA := siteCode) whole).trans l₂)
  have localBound (p : Site) (hp : p ∈ ps) (s t : Spin) : (localCost p s t).natAbs ≤ 2^(n+1) := by
    have src := (length_le_encList_of_mem siteCode (subset hp)).trans l₂
    have nums := length_le_encPair_right encBool (encPair encIntBin encIntBin) p
    exact local_magnitude
      (magnitude ((length_le_encPair_left encIntBin encIntBin p.2).trans (nums.trans src)))
      (magnitude ((length_le_encPair_right encIntBin encIntBin p.2).trans (nums.trans src))) s t
  have width {u : State} {v : Int} (seen : (u,some v) ∈ table ks ps tail) :
      (encIntBin v).length ≤ 2*n+3 := by
    have high : v.natAbs ≤ 2^(2*n+1) := calc
      _ ≤ ps.length*2^(n+1) := run_magnitude (table_attained (row_lookup seen)) localBound
      _ ≤ 2^n*2^(n+1) := Nat.mul_le_mul_right _ (sitesCount.trans Nat.lt_two_pow_self.le)
      _ = _ := by rw [← pow_add,two_mul,Nat.add_assoc]
    rw [length_encIntBin]
    have size := Nat.size_le.mpr (high.trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (Nat.lt_succ_self (2*n+1))))
    omega
  have row {r : State × Option Int} (seen : r ∈ table ks ps tail) : (cellCode r).length ≤ 4*n+40 := by
    have key : (stateCode r.1).length ≤ n+12 := by
      cases ps with
      | nil =>
        change r ∈ base tail at seen
        obtain rfl := List.mem_singleton.mp seen
        have small : (stateCode ((0,0),tail)).length ≤ 12 := by fin_cases tail <;> decide
        change (stateCode ((0,0),tail)).length ≤ n+12
        omega
      | cons p rest =>
        rw [table_cons] at seen
        obtain ⟨u,hu,eq⟩ := List.mem_map.mp seen
        have fixed : u = r.1 := congrArg Prod.fst eq
        rw [← fixed]
        exact ((length_le_encList_of_mem stateCode hu).trans l₁).trans (Nat.le_add_right ..)
    rw [cellCode,length_encPair]
    obtain ⟨u,v⟩ := r
    change (stateCode u).length ≤ n+12 at key
    cases v with
    | none =>
      change 2*(stateCode u).length+1+(encOption encIntBin (none : Option Int)).length ≤ 4*n+40
      rw [encOption_none]
      change 2*(stateCode u).length+1+0 ≤ 4*n+40
      omega
    | some w =>
      have val := width seen
      change 2*(stateCode u).length+1+((encOption encIntBin) (some w)).length ≤ 4*n+40
      rw [encOption_some,List.length_cons]
      omega
  exact (length_encList_le cellCode _ (fun _ h => row h)).trans
    (Nat.mul_le_mul_right _ ((table_rows ks ps tail).trans (max_le (by omega) (by omega))))

#print axioms table_storage

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain
