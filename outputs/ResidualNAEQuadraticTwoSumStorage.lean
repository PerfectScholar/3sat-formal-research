import ResidualNAEQuadraticTwoSumProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum

open Cslib Turing.MultiTapeTM

set_option maxHeartbeats 900000

abbrev encCoord := encPair encIntBin encIntBin
abbrev encCoords := encList encCoord
abbrev encOffer := encPair encCoord encIntBin
abbrev encMenu := encList encOffer
abbrev encMenus := encList encMenu
abbrev encCell := encPair encCoord (encOption encIntBin)
abbrev encProfile := encList encCell
abbrev encBatch := encPair encCoords encMenus

def storageCap (n : Nat) : Nat := (n+1)*(2*(4*n+16)+1)

private theorem magnitude {ms : List Menu} {u : Coord} {v : Int}
    (h : Select ms u v) {b : Nat} (each : ∀ m ∈ ms, ∀ o ∈ m, o.2.natAbs ≤ b) :
    v.natAbs ≤ ms.length*b := by
  induction h with
  | nil => simp
  | @cons m ms o u v ho ht ih =>
    have first := each m List.mem_cons_self o ho
    have rest := ih (fun r hr => each r (List.mem_cons_of_mem _ hr))
    have sum := Int.natAbs_add_le o.2 v
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega

private theorem abs_bound {v : Int} {n : Nat} (h : (encIntBin v).length ≤ n) : v.natAbs ≤ 2^n := by
  rw [length_encIntBin] at h
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem table_storage (ks : List Coord) {ms : List Menu} (whole : List Menu)
    (subset : ms ⊆ whole) (count : ms.length ≤ whole.length) :
    (encProfile (table ks ms)).length ≤ storageCap (encBatch (ks,whole)).length := by
  let n := (encBatch (ks,whole)).length
  have l₁ : (encCoords ks).length ≤ n := length_le_encPair_left encCoords encMenus (ks,whole)
  have l₂ : (encMenus whole).length ≤ n := length_le_encPair_right encCoords encMenus (ks,whole)
  have keysCount : ks.length ≤ n := (SizedListEncoding.length_le (encA := encCoord) ks).trans l₁
  have menuCount : ms.length ≤ n :=
    count.trans ((SizedListEncoding.length_le (encA := encMenu) whole).trans l₂)
  have off (m : Menu) (hm : m ∈ ms) (o : Offer) (ho : o ∈ m) : o.2.natAbs ≤ 2^n := by
    exact abs_bound ((length_le_encPair_right encCoord encIntBin o).trans
      ((length_le_encList_of_mem encOffer ho).trans
        ((length_le_encList_of_mem encMenu (subset hm)).trans l₂)))
  have width {v : Int} {u : Coord} (seen : (u,some v) ∈ table ks ms) :
      (encIntBin v).length ≤ 2*n+2 := by
    have value := magnitude (table_attained (table_row_lookup seen)) off
    have high : v.natAbs ≤ 2^(2*n) := calc
      _ ≤ ms.length*2^n := value
      _ ≤ 2^n*2^n := Nat.mul_le_mul_right _ (menuCount.trans Nat.lt_two_pow_self.le)
      _ = _ := by rw [← pow_add, two_mul]
    rw [length_encIntBin]
    have size := Nat.size_le.mpr (high.trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (Nat.lt_succ_self (2*n))))
    omega
  have row {r : Coord × Option Int} (seen : r ∈ table ks ms) : (encCell r).length ≤ 4*n+16 := by
    have key : (encCoord r.1).length ≤ n+6 := by
      cases ms with
      | nil =>
        change r ∈ base at seen
        obtain rfl := List.mem_singleton.mp seen
        have small : (encCoord (0,0)).length ≤ 6 := by decide
        change (encCoord (0,0)).length ≤ n+6
        omega
      | cons m tail =>
        rw [table_cons] at seen
        obtain ⟨u,hu,eq⟩ := List.mem_map.mp seen
        have fixed : u = r.1 := congrArg Prod.fst eq
        rw [← fixed]
        exact ((length_le_encList_of_mem encCoord hu).trans l₁).trans (Nat.le_add_right ..)
    rw [encCell,length_encPair]
    obtain ⟨u,v⟩ := r
    change (encCoord u).length ≤ n+6 at key
    cases v with
    | none =>
      change 2*(encCoord u).length+1+(encOption encIntBin (none : Option Int)).length ≤ 4*n+16
      rw [encOption_none]
      change 2*(encCoord u).length+1+0 ≤ 4*n+16
      omega
    | some w =>
      have val := width seen
      change 2*(encCoord u).length+1+((encOption encIntBin) (some w)).length ≤ 4*n+16
      rw [encOption_some,List.length_cons]
      omega
  exact (length_encList_le encCell _ (fun _ h => row h)).trans
    (Nat.mul_le_mul_right _ ((table_rows ks ms).trans (max_le (by omega) (by omega))))

#print axioms table_storage

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum
