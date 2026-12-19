import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularColumn

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 2000000

def initial (n : Nat) (m : Int) (rs : Rows) : Rows := rs.map (norm n m)

def stages (n : Nat) (m : Int) (rs : Rows) (k : Nat) : Rows :=
  (List.range k).foldl (fun rows i=>eliminate n m i rows) (initial n m rs)

theorem stages_succ (n : Nat) (m : Int) (rs : Rows) (k : Nat) :
    stages n m rs (k+1)=eliminate n m k (stages n m rs k) := by
  simp [stages,List.range_succ,List.foldl_append]

theorem initial_exact (n : Nat) (m : Int) (rs : Rows) :
    Feasible n m (initial n m rs)↔Feasible n m rs := by
  constructor
  · rintro ⟨z,fit⟩
    exact ⟨z,fun r rm=>(norm_exact n m r z).mp (fit _ (List.mem_map_of_mem rm))⟩
  · rintro ⟨z,fit⟩
    refine ⟨z,?_⟩
    intro r rm
    obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
    exact (norm_exact n m old z).mpr (fit old om)

theorem initial_bound (n : Nat) (m : Int) (rs : Rows) (pos : 0<m) : RowsBound n m (initial n m rs) := by
  intro r rm
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp rm
  exact norm_bounded n m pos old

theorem stages_bound (n : Nat) (m : Int) (rs : Rows) (k : Nat) (hk : k≤n) (pos : 0<m) :
    RowsBound n m (stages n m rs k) := by
  induction k with
  | zero => exact initial_bound n m rs pos
  | succ k ih =>
    rw [stages_succ]
    exact eliminate_bound n m k _ (by omega) pos (ih (by omega))

theorem stages_zero (n : Nat) (m : Int) (rs : Rows) (k : Nat) (hk : k≤n) (pos : 0<m) :
    ∀ j<k,RowsZero (stages n m rs k) j := by
  induction k with
  | zero => intro j h; omega
  | succ k ih =>
    intro j hj
    rw [stages_succ]
    by_cases eq : j=k
    · subst j
      exact eliminate_zero n m k _ (by omega) pos (stages_bound n m rs k (by omega) pos)
    · exact eliminate_preserves_zero n m k j _ (by omega) (ih (by omega) j (by omega))

theorem stages_exact (n : Nat) (m : Int) (rs : Rows) (k : Nat) (hk : k≤n) (pos : 0<m) :
    Feasible n m (stages n m rs k)↔Feasible n m rs := by
  induction k with
  | zero => exact initial_exact n m rs
  | succ k ih =>
    rw [stages_succ]
    exact (eliminate_exact n m k _ (by omega) pos (stages_bound n m rs k (by omega) pos)).trans (ih (by omega))

theorem fold_count (n : Nat) (m : Int) (i : Nat) (s : Packed) (rs : Rows) :
    (rs.foldl (accumulate n m i) s).2.length=s.2.length+rs.length := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    simp [accumulate]
    omega

theorem eliminate_count (n : Nat) (m : Int) (i : Nat) (rs : Rows) :
    (eliminate n m i rs).length=rs.length+1 := by
  have h := fold_count n m i (zeroRow n,[]) rs
  simp [eliminate,prepare,h]

theorem stages_count (n : Nat) (m : Int) (rs : Rows) (k : Nat) :
    (stages n m rs k).length=rs.length+k := by
  induction k with
  | zero => simp [stages,initial]
  | succ k ih => rw [stages_succ,eliminate_count,ih]; omega

def solve (n : Nat) (m : Int) (rs : Rows) : Bool :=
  if 0<m then (stages n m rs n).all (fun r=>r.2==0) else false

theorem solve_exact (n : Nat) (m : Int) (rs : Rows) (pos : 0<m) :
    solve n m rs=true↔Feasible n m rs := by
  let result := stages n m rs n
  have exactResult : Feasible n m result↔Feasible n m rs := stages_exact n m rs n le_rfl pos
  have zero (r : Row) (rm : r∈result) (z : Nat→Int) : value n r z=0 := by
    unfold value
    apply Finset.sum_eq_zero
    intro j jm
    rw [stages_zero n m rs n le_rfl pos j (Finset.mem_range.mp jm) r rm,zero_mul]
  have range := stages_bound n m rs n le_rfl pos
  unfold solve
  rw [ite_eq_left pos,←exactResult]
  change result.all (fun r=>r.2==0)=true↔Feasible n m result
  constructor
  · intro h
    refine ⟨fun _=>0,?_⟩
    intro r rm
    have rhs := beq_iff_eq.mp (List.all_eq_true.mp h r rm)
    simp [Holds,zero r rm,rhs]
  · rintro ⟨z,fit⟩
    apply List.all_eq_true.mpr
    intro r rm
    apply beq_iff_eq.mpr
    have eq := fit r rm
    change (value n r z)%m=r.2%m at eq
    rw [zero r rm,Int.zero_emod,Int.emod_eq_of_lt (range r rm).2.2.1 (range r rm).2.2.2] at eq
    exact eq.symm

#print axioms stages_bound
#print axioms stages_zero
#print axioms stages_exact
#print axioms fold_count
#print axioms stages_count
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular

