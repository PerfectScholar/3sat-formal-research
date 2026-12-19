import ResidualPhaseNeighbourhoodNormalizedOrder

namespace CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private def nameBits (n : Nat) : Nat := Nat.log2 (3*n) + 1

private theorem name_bound {n v : Nat} (ok : v ≤ 3*n) : (encNat v).length ≤ nameBits n := by
  rw [nameBits,encNat_apply,Nat.size_eq_bits_len,Nat.size_le]
  exact lt_of_le_of_lt ok Nat.lt_log2_self

private theorem lit_bound (n v : Nat) (b : Bool) (ok : v ≤ 3*n) :
    (BatchBinary.encLit (v,b)).length ≤ 2 * nameBits n + 2 := by
  have h : (encNat v).length ≤ nameBits n := name_bound ok
  simp only [BatchBinary.encLit,length_encPair,encBool_apply,List.length_singleton]
  omega

private theorem row_bound (n u v : Nat) (a b : Bool) (hu : u ≤ 3*n) (hv : v ≤ 3*n) :
    (BatchBinary.encRow [(u,a),(v,b)]).length ≤ 8 * nameBits n + 10 := by
  have first := lit_bound n u a hu
  have second := lit_bound n v b hv
  simp only [BatchBinary.encRow,encList_cons,encList_nil,List.length_append,length_frame,List.length_nil]
  omega

private theorem cnf_cons (r : Clause Nat) (fs : CNF Nat) :
    (encCNF (r :: fs)).length = 2 * (BatchBinary.encRow r).length + 1 + (encCNF fs).length := by
  change (encList BatchBinary.encRow (r :: fs)).length = _
  rw [encList_cons,List.length_append,length_frame]
  rfl

private theorem formula_bound (n k : Nat) (le : k ≤ n) :
    (encCNF (formula k)).length ≤ k * (32 * nameBits n + 42) := by
  induction k with
  | zero => rw [formula,Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
    have tail := ih (by omega)
    have a := row_bound n (3*k) (3*k+1) false true (by omega) (by omega)
    have b := row_bound n (3*k) (3*k+2) true true (by omega) (by omega)
    change (encCNF ([(3*k,false),(3*k+1,true)] :: [(3*k,true),(3*k+2,true)] :: formula k)).length ≤ _
    rw [cnf_cons,cnf_cons,Nat.succ_mul k (32 * nameBits n + 42)]
    omega

private theorem pivots_bound (n k : Nat) (le : k ≤ n) :
    (encList encNat (pivots k)).length ≤ k * (2 * nameBits n + 1) := by
  induction k with
  | zero => simp [pivots]
  | succ k ih =>
    have tail := ih (by omega)
    have head : (encNat (3*k)).length ≤ nameBits n := name_bound (by omega)
    rw [pivots,encList_cons,List.length_append,length_frame,Nat.succ_mul k (2 * nameBits n + 1)]
    omega

theorem input_bits (k : Nat) :
    (encPair encSplit (encList encNat) (input k,pivots k)).length ≤
      k * (514 * nameBits k + 673) + 25 := by
  have body := formula_bound k k (le_refl _)
  have order := pivots_bound k k (le_refl _)
  have empty : (encCNF ([] : CNF Nat)).length = 0 := rfl
  have mix : 16 * (k * (32 * nameBits k + 42)) + k * (2 * nameBits k + 1) =
      k * (514 * nameBits k + 673) := by ring
  change (encPair encSplit (encList encNat) ((([],[]),[([formula k],[[]])]),pivots k)).length ≤ _
  simp only [encSplit,encPairCNF,encGroups,encPhases,length_encPair,encList_cons,encList_nil,
    List.length_append,length_frame,List.length_nil,empty]
  omega

private theorem leftCount_le_bits (s : Split) : leftCount s ≤ (encSplit s).length := by
  have grow (gs : List Group) : (gs.map fun g => g.1.length).sum ≤ (encGroups gs).length := by
    induction gs with
    | nil => exact le_rfl
    | cons g gs ih =>
      have l := length_le_length_encList encCNF g.1
      simp only [encGroups,encPhases,List.map_cons,List.sum_cons,encList_cons,length_encPair,
        List.length_append,length_frame] at ih ⊢
      omega
  have h := grow s.2
  simp only [leftCount,encSplit,length_encPair]
  omega

theorem normalized_output_bits (k : Nat) {order : List Nat} (perm : order.Perm (pivots k)) :
    2^k ≤ (encSplit (runNormalized (input k) order)).length :=
  (normalized_exponential_of_perm k perm).symm.trans_le (leftCount_le_bits _)

end CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower.input_bits
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower.normalized_output_bits
