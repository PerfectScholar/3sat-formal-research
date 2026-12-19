import ResidualNAEQuadraticCliqueSymmetricPairSchur

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.MatrixGuard

open scoped Matrix BigOperators
open Cslib (RowTable)
open Cslib.LinearAlgebra
open Matrix

set_option maxHeartbeats 2450000

def diagonal (es : List Coupling) (p : Key) : ℚ := (-2*lock es p : Int)

def coefficient (es : List Coupling) (ps : List Key) (i j : Nat) : ℚ :=
  if i = j then diagonal es (ps.getD i (0,0))
  else if i < j then (bias es (ps.getD i (0,0)) (ps.getD j (0,0)) : Int)
  else (bias es (ps.getD j (0,0)) (ps.getD i (0,0)) : Int)

def block (es : List Coupling) (ps : List Key) : Matrix (Fin ps.length) (Fin ps.length) ℚ :=
  Matrix.of (fun i j => coefficient es ps i.val j.val)

def column (es : List Coupling) (p : Key) (ps : List Key) (i : Fin ps.length) : ℚ :=
  (bias es p (ps.getD i.val (0,0)) : Int)

def borderEntry (es : List Coupling) (p : Key) (ps : List Key) (i j : Nat) : ℚ :=
  if i = 0 then
    if j = 0 then -1 else (bias es p (ps.getD (j-1) (0,0)) : Int)
  else if j = 0 then 0 else coefficient es ps (i-1) (j-1)

def system (es : List Coupling) (p : Key) (ps : List Key) : LinearSystemInput :=
  ⟨RowTable.tabulate (ps.length+1) (ps.length+1) (borderEntry es p ps),
    0 :: ps.map (fun q => (bias es p q : ℤ))⟩

def step (es : List Coupling) (p : Key) (ps : List Key) : Bool :=
  let sys := system es p ps
  (ratSolve sys).solution.elim false (fun x => decide (x.getD 0 0 ≤ diagonal es p))

def check (es : List Coupling) (ps : List Key) : Bool :=
  (tails ps).all (fun pt => step es pt.1 pt.2)

private theorem coeff_symmetric (es : List Coupling) (ps : List Key) (i j : Nat) :
    coefficient es ps i j = coefficient es ps j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [coefficient,h,h.ne,ne_of_gt h,not_lt_of_ge h.le]
  · rfl
  · simp [coefficient,h,h.ne,ne_of_gt h,not_lt_of_ge h.le]

theorem block_symmetric (es : List Coupling) (ps : List Key) : (block es ps)ᵀ = block es ps := by
  ext i j
  exact coeff_symmetric es ps j i

private theorem block_tail (es : List Coupling) (p : Key) (ps : List Key) (i j : Fin ps.length) :
    block es (p::ps) i.succ j.succ = block es ps i j := by
  simp [block,coefficient,List.getD_eq_getElem?_getD]

private theorem block_head (es : List Coupling) (p : Key) (ps : List Key) (j : Fin ps.length) :
    block es (p::ps) 0 j.succ = column es p ps j := by
  simp [block,coefficient,column,List.getD_eq_getElem?_getD]

private theorem block_column (es : List Coupling) (p : Key) (ps : List Key) (i : Fin ps.length) :
    block es (p::ps) i.succ 0 = column es p ps i := by
  rw [← block_head]
  exact coeff_symmetric es (p::ps) i.succ.val 0

theorem block_value (es : List Coupling) (p : Key) (ps : List Key)
    (v : Fin (ps.length+1) → ℚ) :
    Schur.form (block es (p::ps)) v =
      Schur.extended (block es ps) (column es p ps) (diagonal es p) (v 0) (fun i => v i.succ) := by
  have head : block es (p::ps) 0 0 = diagonal es p := by rfl
  change (∑ i : Fin (ps.length+1), v i*(∑ j : Fin (ps.length+1), block es (p::ps) i j*v j)) = _
  rw [Fin.sum_univ_succ]
  simp only [Schur.form,Schur.extended,dotProduct,Matrix.mulVec,Fin.sum_univ_succ,
    block_head,block_tail,block_column,head,mul_add,Finset.sum_add_distrib]
  have uniform : (∑ i : Fin ps.length, v i.succ * (column es p ps i * v 0)) =
      v 0 * ∑ i : Fin ps.length, column es p ps i * v i.succ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [uniform]
  ring

private theorem appended_nonneg_iff (es : List Coupling) (p : Key) (ps : List Key) :
    Schur.Nonnegative (block es (p::ps)) ↔
      ∀ t z, 0 ≤ Schur.extended (block es ps) (column es p ps) (diagonal es p) t z := by
  constructor
  · intro h t z
    have low := h (Fin.cons t z)
    rw [block_value] at low
    simpa only [Fin.cons_zero,Fin.cons_succ] using low
  · intro h v
    rw [block_value]
    exact h _ _

theorem system_solution (es : List Coupling) (p : Key) (ps : List Key)
    (v : Fin (ps.length+1) → ℚ) :
    (system es p ps).matrix.toMatrix *ᵥ v = (fun i => (system es p ps).rhs.getD i.val 0) ↔
      block es ps *ᵥ (fun j => v j.succ) = column es p ps ∧
        v 0 = column es p ps ⬝ᵥ (fun j => v j.succ) := by
  let A : Matrix (Fin (ps.length+1)) (Fin (ps.length+1)) ℚ := (system es p ps).matrix.toMatrix
  change A *ᵥ v = (fun i : Fin (ps.length+1) => (system es p ps).rhs.getD i.val 0) ↔ _
  have entry (i j : Fin (ps.length+1)) : A i j = borderEntry es p ps i.val j.val := by
    change (RowTable.tabulate (ps.length+1) (ps.length+1) (borderEntry es p ps)).entry i.val j.val = _
    rw [RowTable.entry_tabulate,ite_eq_left ⟨i.isLt,j.isLt⟩]
  have mul_head : (A *ᵥ v) 0 =
      -(v 0) + column es p ps ⬝ᵥ (fun j => v j.succ) := by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,entry,Fin.val_zero,Fin.val_succ]
    simp [borderEntry,column]
  have mul_tail (i : Fin ps.length) : (A *ᵥ v) i.succ =
      (block es ps *ᵥ (fun j => v j.succ)) i := by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,entry,Fin.val_zero,Fin.val_succ]
    simp [borderEntry,block]
  have rhs_head : (system es p ps).rhs.getD 0 0 = 0 := rfl
  have rhs_tail (i : Fin ps.length) : (system es p ps).rhs.getD i.succ.val 0 = column es p ps i := by
    simp [system,column,List.getD_eq_getElem?_getD]
  constructor
  · intro solves
    have top := congrFun solves 0
    rw [mul_head,Fin.val_zero,rhs_head] at top
    exact ⟨funext fun i => by simpa only [mul_tail,rhs_tail] using congrFun solves i.succ,by linarith⟩
  · rintro ⟨tail,head⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [mul_head,Fin.val_zero,rhs_head,head,neg_add_cancel]
    · rw [mul_tail,rhs_tail,tail]

private theorem step_spec (es : List Coupling) (p : Key) (ps : List Key) :
    Schur.Nonnegative (block es (p::ps)) ↔
      Schur.Nonnegative (block es ps) ∧ step es p ps = true := by
  rw [appended_nonneg_iff]
  let sys := system es p ps
  have spec := ratSolve_spec sys
  change (_ ↔ _ ∧ (ratSolve sys).solution.elim false (fun x => decide (x.getD 0 0 ≤ diagonal es p)) = true)
  cases h : (ratSolve sys).solution with
  | none =>
    simp only [Option.elim_none,Bool.false_eq_true,and_false,iff_false]
    intro safe
    obtain ⟨x,solve⟩ := Schur.solution_of_safe_extension (block_symmetric es ps) safe
    apply spec.2.mp h
    let v : Fin (ps.length+1) → ℚ := Fin.cons (column es p ps ⬝ᵥ x) x
    have after : (fun j : Fin ps.length => v j.succ) = x := by
      funext j
      simp only [v,Fin.cons_succ]
    have now : v 0 = column es p ps ⬝ᵥ x := rfl
    exact ⟨v,(system_solution es p ps v).mpr (by rw [after,now]; exact ⟨solve,rfl⟩)⟩
  | some x =>
    have actual := (spec.1 x h).2
    obtain ⟨solve,read⟩ := (system_solution es p ps (fun i => x.getD i.val 0)).mp actual
    change x.getD 0 0 = _ at read
    simp only [Option.elim_some,decide_eq_true_eq]
    rw [read]
    exact Schur.extend_of_solution (block_symmetric es ps) solve (diagonal es p)

private theorem check_cons (es : List Coupling) (p : Key) (ps : List Key) :
    check es (p::ps) = (step es p ps && check es ps) := by
  have eq : tails (p::ps) = (p,ps)::tails ps := by
    simp only [tails,List.zipIdx_cons',List.map_cons,List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
    rfl
  rw [check,eq,List.all_cons,← check]

theorem check_iff (es : List Coupling) (ps : List Key) :
    check es ps = true ↔ Schur.Nonnegative (block es ps) := by
  induction ps with
  | nil => simp [check,tails,Schur.Nonnegative,Schur.form,dotProduct]
  | cons p ps ih => rw [check_cons,Bool.and_eq_true_iff,ih,step_spec,and_comm]

private theorem sum_indexed (f : α → ℚ) (xs : List α) (default : α) :
    (∑ i : Fin xs.length, f (xs.getD i.val default)) = (xs.map f).sum := by
  rw [← List.sum_ofFn,← List.ofFn_getElem_eq_map]
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext i
  rw [List.getD_eq_getElem _ _ i.isLt]

def realValues (a : Nat → Bool) (ps : List Key) (i : Fin ps.length) : ℚ :=
  (difference a (ps.getD i.val (0,0)) : Int)

private theorem scaled_bonds (ps : List Key) (x : ℚ) (f g : Key → ℚ) :
    (ps.map (fun q => 2*f q*x*g q)).sum = 2*x*(ps.map (fun q => f q*g q)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem defect_is_form (es : List Coupling) (ps : List Key) (a : Nat → Bool) :
    (defectEnergy es ps a : ℚ) = Schur.form (block es ps) (realValues a ps) := by
  induction ps with
  | nil => simp [defectEnergy,pairs,tails,Schur.form,dotProduct]
  | cons p ps ih =>
    rw [block_value]
    have zero : realValues a (p::ps) 0 = (difference a p : ℚ) := rfl
    have tail : (fun i : Fin ps.length => realValues a (p::ps) i.succ) = realValues a ps := rfl
    rw [zero,tail,Schur.extended,← ih]
    have cross : column es p ps ⬝ᵥ realValues a ps =
        (ps.map (fun q => (bias es p q : ℚ)*(difference a q : ℚ))).sum :=
      sum_indexed (fun q => (bias es p q : ℚ)*(difference a q : ℚ)) ps (0,0)
    rw [cross]
    simp only [defectEnergy,pairs_cons,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
      List.map_map,Function.comp_def,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_pow,
      Int.cast_ofNat,Int.cast_list_sum,diagonal]
    rw [scaled_bonds]
    ring

theorem check_sound (es : List Coupling) (ps : List Key) (good : check es ps = true) (a : Nat → Bool) :
    0 ≤ defectEnergy es ps a := by
  have low := (check_iff es ps).mp good (realValues a ps)
  rw [← defect_is_form] at low
  exact_mod_cast low

#print axioms check_iff
#print axioms defect_is_form
#print axioms check_sound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.MatrixGuard
