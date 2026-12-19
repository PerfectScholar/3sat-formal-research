import ResidualNAEQuadraticCliqueSymmetricPairMatrixGuard
import ResidualNAEQuadraticCliqueSymmetricPairSupport

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open TwoPortPrices (atMask)
open DensePairs.SoftLock.PairBand (endpoints)
open Cslib.LinearAlgebra
open scoped Matrix

set_option maxHeartbeats 2550000

def cross (es : List Coupling) (root : Key) (a : Nat → Bool) (q : Key) : Int :=
  2*bias es root q*difference a root*difference a q

def branchEnergy (es : List Coupling) (root : Key) (ps : List Key) (a : Nat → Bool) : Int :=
  defectEnergy es ps a + (ps.map (cross es root a)).sum

theorem root_decomposition (es : List Coupling) (root : Key) (ps : List Key) (a : Nat → Bool) :
    defectEnergy es (root::ps) a =
      penalty es root*(difference a root)^2 + branchEnergy es root ps a := by
  simp only [defectEnergy,pairs_cons,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    List.map_map,Function.comp_def,penalty,branchEnergy]
  rw [show ps.map (fun q => 2*bias es root q*difference a root*difference a q) =
    ps.map (cross es root a) from rfl]
  ring

def matrixDebit (es : List Coupling) (root : Key) (ps : List Key) : Option Int :=
  if MatrixGuard.check es ps then
    ((ratSolve (MatrixGuard.system es root ps)).solution).map (fun x => (x.getD 0 0).floor)
  else none

private theorem branch_form (es : List Coupling) (root : Key) (ps : List Key) (a : Nat → Bool) :
    (branchEnergy es root ps a : ℚ) = Schur.extended (MatrixGuard.block es ps)
      (MatrixGuard.column es root ps) 0 (difference a root : ℚ) (MatrixGuard.realValues a ps) := by
  have h := MatrixGuard.defect_is_form es (root::ps) a
  rw [root_decomposition,MatrixGuard.block_value] at h
  have head : MatrixGuard.realValues a (root::ps) 0 = (difference a root : ℚ) := rfl
  have tail : (fun i : Fin ps.length => MatrixGuard.realValues a (root::ps) i.succ) =
      MatrixGuard.realValues a ps := rfl
  rw [head,tail] at h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Schur.extended,MatrixGuard.diagonal,
    penalty,Int.cast_neg,Int.cast_ofNat] at h ⊢
  linarith only [h]

theorem matrix_debit_sound (es : List Coupling) (root : Key) (ps : List Key) {m : Int}
    (hit : matrixDebit es root ps = some m) (a : Nat → Bool) :
    -m*(difference a root)^2 ≤ branchEnergy es root ps a := by
  unfold matrixDebit at hit
  split at hit
  next ok =>
    obtain ⟨x,solved,rfl⟩ := Option.map_eq_some_iff.mp hit
    let v := fun i : Fin (ps.length+1) => x.getD i.val 0
    have spec := (ratSolve_spec (MatrixGuard.system es root ps)).1 x solved
    obtain ⟨solve,read⟩ := (MatrixGuard.system_solution es root ps v).mp spec.2
    have value := branch_form es root ps a
    rw [Schur.completed_square (MatrixGuard.block_symmetric es ps) solve] at value
    have safe := (MatrixGuard.check_iff es ps).mp ok
    have positive := safe (MatrixGuard.realValues a ps + (difference a root : ℚ) • (fun j => v j.succ))
    change x.getD 0 0 = _ at read
    rw [← read] at value
    have low : -(x.getD 0 0)*(difference a root : ℚ)^2 ≤ (branchEnergy es root ps a : ℚ) := by
      rw [value,zero_sub]
      exact le_add_of_nonneg_left positive
    by_cases zero : difference a root = 0
    · rw [zero]
      have nonnegative : (0 : ℚ) ≤ (branchEnergy es root ps a : ℚ) := by
        simpa only [zero,Int.cast_zero,zero_pow (by decide : (2 : Nat) ≠ 0),mul_zero] using low
      simpa only [zero_pow (by decide : (2 : Nat) ≠ 0),mul_zero] using
        (show 0 ≤ branchEnergy es root ps a by exact_mod_cast nonnegative)
    · have square : (difference a root)^2 = 1 := by
        rcases difference_values a root with h | h | h
        · norm_num [h]
        · exact (zero h).elim
        · norm_num [h]
      have castSquare : (difference a root : ℚ)^2 = 1 := by exact_mod_cast square
      rw [castSquare,mul_one] at low
      have bound : ((-(branchEnergy es root ps a) : Int) : ℚ) ≤ x.getD 0 0 := by
        rw [Int.cast_neg]
        linarith only [low]
      have rounded := Int.le_floor.mpr bound
      change -(branchEnergy es root ps a) ≤ (x.getD 0 0).floor at rounded
      rw [square,mul_one]
      omega
  next => cases hit

def rootTerm (es : List Coupling) (root q : Key) : SignedInteraction.Term :=
  ((q.1,q.1),(bond es (root,q),0,0,0))

def cutRows (es : List Coupling) (root : Key) (ps : List Key) : List SignedInteraction.Term :=
  supportTerms es ps ++ ps.map (rootTerm es root)

def cutDebit (es : List Coupling) (root : Key) (ps : List Key) : Option Int :=
  if supportCheck es ps then
    let rows := cutRows es root ps
    some ((baseline rows : Int) - (SignedInteraction.preparedPrice rows : Int))
  else none

private theorem cut_rows_valid (es : List Coupling) (root : Key) (ps : List Key) :
    ∀ r ∈ cutRows es root ps, r.1.1 = r.1.2 ∨ SignedInteraction.Submodular r.2 := by
  intro r hr
  rcases List.mem_append.mp hr with first | rest
  · exact rows_submodular es ps r first
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp rest
    exact .inl rfl

private theorem cut_score (es : List Coupling) (root : Key) (ps : List Key) (b : Nat → Bool) :
    (SignedInteraction.score (cutRows es root ps) b : Int) =
      baseline (cutRows es root ps) + supportEnergy es ps b +
        (ps.map (fun q => if b q.1 then -(bond es (root,q) : Int) else 0)).sum := by
  have tail : ((ps.map (fun q => (atMask (rootTerm es root q).2 (b q.1) (b q.1) : Int))).sum) =
      ((ps.map (fun q => ((rootTerm es root q).2.empty : Int))).sum) +
      (ps.map (fun q => if b q.1 then -(bond es (root,q) : Int) else 0)).sum := by
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    cases b q.1 <;> simp [rootTerm,atMask,TwoPortPrices.Prices.empty]
  have scoreAppend (xs ys : List SignedInteraction.Term) :
      SignedInteraction.score (xs++ys) b = SignedInteraction.score xs b + SignedInteraction.score ys b := by
    simp only [SignedInteraction.score,List.map_append,List.sum_append]
  rw [cutRows,scoreAppend,Int.natCast_add,support_score]
  simp only [baseline,List.map_append,List.sum_append,Int.natCast_add]
  rw [show (SignedInteraction.score (ps.map (rootTerm es root)) b : Int) =
      (ps.map (fun q => (atMask (rootTerm es root q).2 (b q.1) (b q.1) : Int))).sum from by
        simp only [SignedInteraction.score,Nat.cast_list_sum,List.map_map,Function.comp_def]
        rfl,tail]
  simp only [Nat.cast_list_sum,List.map_map,Function.comp_def]
  ring

theorem cut_debit_sound (es : List Coupling) (root : Key) {ps : List Key}
    (nd : (endpoints ps).Nodup) {m : Int} (hit : cutDebit es root ps = some m) (a : Nat → Bool) :
    -m*(difference a root)^2 ≤ branchEnergy es root ps a := by
  unfold cutDebit at hit
  split at hit
  next safe =>
    cases Option.some.inj hit
    by_cases zero : difference a root = 0
    · have positive := support_check_sound es nd safe a
      have links : ps.map (cross es root a) = ps.map (fun _ => (0 : Int)) :=
        List.map_congr_left (fun q _ => by simp [cross,zero])
      simpa [zero,branchEnergy,links] using positive
    · let b := supportOf ps a
      let rows := cutRows es root ps
      have least := SignedInteraction.prepared_price_exact rows (cut_rows_valid es root ps)
      have lower : (SignedInteraction.preparedPrice rows : Int) ≤ (SignedInteraction.score rows b : Int) := by
        exact_mod_cast least.2 b
      change (SignedInteraction.preparedPrice (cutRows es root ps) : Int) ≤ _ at lower
      rw [cut_score es root ps b] at lower
      have square : (difference a root)^2 = 1 := by
        rcases difference_values a root with n | n | n
        · norm_num [n]
        · exact (zero n).elim
        · norm_num [n]
      have links : (ps.map (fun q => if b q.1 then -(bond es (root,q) : Int) else 0)).sum ≤
          (ps.map (cross es root a)).sum := by
        apply sum_pointwise
        intro q hq
        change (if supportOf ps a q.1 then _ else _) ≤ _
        rw [support_of_mem nd a hq]
        have bound := signed_bond_bound (bias es root q) _ _ (difference_values a root) (difference_values a q)
        simpa [bond,cross,zero] using bound
      have internal := support_lower_bound es nd a
      change supportEnergy es ps b ≤ _ at internal
      change -((baseline (cutRows es root ps) : Int) - (SignedInteraction.preparedPrice (cutRows es root ps) : Int)) *
        (difference a root)^2 ≤ branchEnergy es root ps a
      rw [square,mul_one,branchEnergy]
      omega
  next => cases hit

def best (a b : Option Int) : Option Int :=
  match a,b with
  | none, r => r
  | l, none => l
  | some x, some y => some (min x y)

def debit (es : List Coupling) (root : Key) (ps : List Key) : Option Int :=
  best (matrixDebit es root ps) (cutDebit es root ps)

theorem debit_sound (es : List Coupling) (root : Key) {ps : List Key}
    (nd : (endpoints ps).Nodup) {m : Int} (hit : debit es root ps = some m) (a : Nat → Bool) :
    -m*(difference a root)^2 ≤ branchEnergy es root ps a := by
  have fromEither : matrixDebit es root ps = some m ∨ cutDebit es root ps = some m := by
    unfold debit best at hit
    split at hit
    · exact .inr hit
    · exact .inl hit
    · rename_i u v first second
      have eq := Option.some.inj hit
      rcases min_cases u v with ⟨h,_⟩ | ⟨h,_⟩
      · exact .inl (first.trans (congrArg some (h.symm.trans eq)))
      · exact .inr (second.trans (congrArg some (h.symm.trans eq)))
  exact fromEither.elim (fun h => matrix_debit_sound es root ps h a) (fun h => cut_debit_sound es root nd h a)

#print axioms root_decomposition
#print axioms matrix_debit_sound
#print axioms cut_debit_sound
#print axioms debit_sound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit
