import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicPrecisionCapture

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators Matrix
set_option maxHeartbeats 3000000

def Congruent (n k : Nat) (r w : Row) : Prop :=
  (∀ i<n,Int.ModEq (modulus k) (coeff r i) (coeff w i)) ∧
    Int.ModEq (modulus k) r.2 w.2

def combination (n : Nat) (c d : Int) (p r : Row) : Row :=
  ((List.range n).map (fun i=>c*coeff r i-d*coeff p i),c*r.2-d*p.2)

theorem combination_coeff (n : Nat) (c d : Int) (p r : Row) (i : Nat) (hi : i<n) :
    coeff (combination n c d p r) i=c*coeff r i-d*coeff p i :=
  List.getD_map_range _ 0 hi

theorem source_in_span (n : Nat) (rs : Rows) (r : Row) (rm : r∈rs) : InRowSpan n rs r := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem rm
  have eq : (fun j=>(rowVector n rs[i] j:ℚ))=source n rs ⟨i,hi⟩ := by
    funext j
    exact (source_entry n rs ⟨i,hi⟩ j).symm
  unfold InRowSpan
  rw [eq]
  exact Submodule.subset_span (Set.mem_range_self _)

theorem combination_in_span (n : Nat) (rs : Rows) (c d : Int) (p r : Row)
    (hp : InRowSpan n rs p) (hr : InRowSpan n rs r) : InRowSpan n rs (combination n c d p r) := by
  let space := Submodule.span ℚ (Set.range (source n rs))
  have eq : (fun j=>(rowVector n (combination n c d p r) j:ℚ))=
      (c:ℚ) • (fun j=>(rowVector n r j:ℚ))-(d:ℚ) • (fun j=>(rowVector n p j:ℚ)) := by
    funext j
    by_cases hi : j.val<n
    · simp [rowVector,integerCell,hi,combination_coeff n c d p r _ hi]
    · simp [rowVector,integerCell,hi,combination,Int.cast_sub,Int.cast_mul]
  change _∈space
  rw [eq]
  exact space.sub_mem (space.smul_mem _ hr) (space.smul_mem _ hp)

theorem half_in_span (n : Nat) (rs : Rows) (r : Row) (hr : InRowSpan n rs r)
    (even : ∀ i<n,coeff r i%2=0) (rhsEven : r.2%2=0) : InRowSpan n rs (half n r) := by
  let space := Submodule.span ℚ (Set.range (source n rs))
  have eq : (fun j=>(rowVector n (half n r) j:ℚ))=(1/2:ℚ) • (fun j=>(rowVector n r j:ℚ)) := by
    funext j
    have scale : (2:Int)*integerCell n (half n r) j.val=integerCell n r j.val := by
      by_cases hi : j.val<n
      · simp only [integerCell,hi,ite_true,half_coeff n r _ hi]
        have he := even j.val hi
        omega
      · simp only [integerCell,hi,ite_false,half]
        omega
    change (integerCell n (half n r) j.val:ℚ)=(1/2:ℚ)*(integerCell n r j.val:ℚ)
    have castEq : (2:ℚ)*(integerCell n (half n r) j.val:ℚ)=(integerCell n r j.val:ℚ) := by exact_mod_cast scale
    linarith
  change _∈space
  rw [eq]
  exact space.smul_mem _ hr

theorem reduce_congruent (n k : Nat) (r : Row) : Congruent n k (reduce n k r) r := by
  refine ⟨?_,Int.mod_modEq _ _⟩
  intro i hi
  rw [reduce_coeff n k r i hi]
  exact Int.mod_modEq _ _

theorem clear_congruent (n k i : Nat) (p r P R : Row)
    (hp : Congruent n k p P) (hr : Congruent n k r R) :
    Congruent n k (clear n k i p r) (combination n (coeff p i) (coeff r i) P R) := by
  refine ⟨?_,?_⟩
  · intro j hj
    rw [clear_coeff n k i p r j hj,combination_coeff n (coeff p i) (coeff r i) P R j hj]
    exact (Int.mod_modEq _ _).trans (((hr.1 j hj).mul_left _).sub ((hp.1 j hj).mul_left _))
  · exact (Int.mod_modEq _ _).trans ((hr.2.mul_left _).sub (hp.2.mul_left _))

theorem congruent_parity (n k : Nat) (r w : Row) (pos : 0<k)
    (con : Congruent n k r w) (a : Nat→Bool) :
    (equation n r).Holds a↔(equation n w).Holds a := by
  let z := fun i=>PrimitiveModFour.truth (a i)
  have matchZ : Matches z a := fun _=>Int.ModEq.rfl
  rw [equation_exact n r z a matchZ,equation_exact n w z a matchZ]
  have vals : Int.ModEq 2 (value n r z) (value n w z) :=
    Int.ModEq.sum (fun i im=>((con.1 i (Finset.mem_range.mp im)).of_dvd (two_dvd_modulus k pos)).mul_right (z i))
  have rhs := con.2.of_dvd (two_dvd_modulus k pos)
  exact ⟨fun h=>vals.symm.trans (h.trans rhs),fun h=>vals.trans (h.trans rhs.symm)⟩

theorem half_congruent (n k : Nat) (r w : Row) (con : Congruent n (k+1) r w)
    (even : ∀ i<n,coeff r i%2=0) (rhsEven : r.2%2=0) :
    (∀ i<n,coeff w i%2=0) ∧ w.2%2=0 ∧ Congruent n k (half n r) (half n w) := by
  have wEven (i : Nat) (hi : i<n) : coeff w i%2=0 := by
    have eq := (con.1 i hi).of_dvd (two_dvd_modulus (k+1) (by omega))
    change coeff r i%2=coeff w i%2 at eq
    exact eq.symm.trans (even i hi)
  have wRhs : w.2%2=0 := by
    have eq := con.2.of_dvd (two_dvd_modulus (k+1) (by omega))
    change r.2%2=w.2%2 at eq
    exact eq.symm.trans rhsEven
  refine ⟨wEven,wRhs,?_,?_⟩
  · intro i hi
    have e := con.1 i hi
    rw [modulus_succ] at e
    have er : coeff r i=2*(coeff r i/2) := by have h:=even i hi; omega
    have ew : coeff w i=2*(coeff w i/2) := by have h:=wEven i hi; omega
    rw [er,ew] at e
    rw [half_coeff n r i hi,half_coeff n w i hi]
    exact Int.ModEq.mul_left_cancel' (by decide : (2:Int)≠0) e
  · have e := con.2
    rw [modulus_succ] at e
    have er : r.2=2*(r.2/2) := by omega
    have ew : w.2=2*(w.2/2) := by omega
    rw [er,ew] at e
    exact Int.ModEq.mul_left_cancel' (by decide : (2:Int)≠0) e

def SpanParity (n : Nat) (rs : Rows) (a : Nat→Bool) : Prop :=
  ∀ w,InRowSpan n rs w → (equation n w).Holds a

def Witnessed (n : Nat) (rs : Rows) (a : Nat→Bool) (s : State) : Prop :=
  s.learned.Holds a ∧ ∀ r∈s.data,∃ w,InRowSpan n rs w ∧ Congruent n s.precision r w

def LiveWitnessed (n : Nat) (rs : Rows) (a : Nat→Bool) (s : Option State) : Prop :=
  s.elim False (Witnessed n rs a)

theorem initial_witnessed (n k : Nat) (rs : Rows) (a : Nat→Bool) :
    Witnessed n rs a (Dyadic.initial n k rs) := by
  refine ⟨by simp [Dyadic.initial,AffineSystem.Holds],?_⟩
  intro r rm
  obtain ⟨w,wm,rfl⟩ := List.mem_map.mp rm
  exact ⟨w,source_in_span n rs w wm,reduce_congruent n k w⟩

theorem pivot_witnessed (n : Nat) (rs : Rows) (a : Nat→Bool) (s : State) (p : Nat×Row)
    (pos : 0<s.precision) (h : choose s=some p) (fit : Witnessed n rs a s)
    (all : SpanParity n rs a) : Witnessed n rs a (pivotStep n s p) := by
  have pm := (choose_some s p h).2.1
  obtain ⟨P,pSpan,pCong⟩ := fit.2 p.2 pm
  have parity := (congruent_parity n s.precision p.2 P pos pCong a).mpr (all P pSpan)
  refine ⟨?_,?_⟩
  · exact fun e em=>by
      rcases List.mem_cons.mp em with rfl|old
      · exact parity
      · exact fit.1 _ old
  · intro r rm
    obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
    obtain ⟨R,rSpan,rCong⟩ := fit.2 old om
    exact ⟨_,combination_in_span n rs _ _ P R pSpan rSpan,clear_congruent n s.precision p.1 p.2 old P R pCong rCong⟩

theorem half_witnessed (n : Nat) (rs : Rows) (a : Nat→Bool) (s : State)
    (pos : 0<s.precision) (h : choose s=none) (evenRhs : oddRhs s=false)
    (ok : Valid n s) (fit : Witnessed n rs a s) : Witnessed n rs a (halfStep n s) := by
  refine ⟨fit.1,?_⟩
  intro r rm
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
  obtain ⟨w,span,con⟩ := fit.2 old om
  have eq : s.precision=s.precision-1+1 := by omega
  have rhs : old.2%2=0 := by
    have no := List.any_eq_false.mp evenRhs old om
    simp at no
    exact Int.emod_eq_zero_of_dvd no
  have h' := half_congruent n (s.precision-1) old w (by rwa [←eq]) (no_odd n s ok h old om) rhs
  exact ⟨half n w,half_in_span n rs w span h'.1 h'.2.1,h'.2.2⟩

theorem odd_rhs_impossible (n : Nat) (rs : Rows) (a : Nat→Bool) (s : State)
    (pos : 0<s.precision) (h : choose s=none) (bad : oddRhs s=true)
    (ok : Valid n s) (fit : Witnessed n rs a s) (all : SpanParity n rs a) : False := by
  obtain ⟨r,rm,odd⟩ := List.any_eq_true.mp bad
  obtain ⟨w,span,con⟩ := fit.2 r rm
  have parity := (congruent_parity n s.precision r w pos con a).mpr (all w span)
  let z := fun i=>PrimitiveModFour.truth (a i)
  have live := (equation_exact n r z a (fun _=>Int.ModEq.rfl)).mp parity
  exact odd_rhs_reject n 1 r (by decide) (no_odd n s ok h r rm) (beq_iff_eq.mp odd) z live

theorem tick_witnessed (n : Nat) (rs : Rows) (a : Nat→Bool) (s : Option State)
    (ok : WellFormed n s) (fit : LiveWitnessed n rs a s) (all : SpanParity n rs a) :
    LiveWitnessed n rs a (tick n s) := by
  cases s with
  | none => exact False.elim fit
  | some s =>
    change LiveWitnessed n rs a (step n s)
    by_cases zero : s.precision=0
    · rw [step,ite_eq_left zero]; exact fit
    · cases h : choose s with
      | some p =>
        rw [step,ite_eq_right zero,h]
        exact pivot_witnessed n rs a s p (Nat.pos_of_ne_zero zero) h fit all
      | none =>
        cases bad : oddRhs s
        · simp only [step,ite_eq_right zero,h,bad,Bool.false_eq_true,ite_false]
          exact half_witnessed n rs a s (Nat.pos_of_ne_zero zero) h bad ok fit
        · exact False.elim (odd_rhs_impossible n rs a s (Nat.pos_of_ne_zero zero) h bad ok fit all)

theorem iterate_witnessed (n k : Nat) (rs : Rows) (a : Nat→Bool) (j : Nat)
    (all : SpanParity n rs a) :
    LiveWitnessed n rs a ((tick n)^[j] (some (Dyadic.initial n k rs))) := by
  induction j with
  | zero => exact initial_witnessed n k rs a
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact tick_witnessed _ _ _ _ (iterate_valid _ _ _ (initial_valid n k rs)) ih all

theorem board_from_integral_span (n k : Nat) (rs : Rows) (a : Nat→Bool)
    (all : SpanParity n rs a) : (board n k rs).Holds a := by
  have h := iterate_witnessed n k rs a (n+k) all
  change LiveWitnessed n rs a (finish n k rs) at h
  cases state : finish n k rs with
  | none => rw [state] at h; exact False.elim h
  | some s =>
    rw [state] at h
    rw [board,state]
    exact h.1

theorem complete_span_exact (n : Nat) (rs : Rows) (a : Nat→Bool) :
    (completeBoard n rs).Holds a↔SpanParity n rs a :=
  ⟨fun base w hw=>complete_board_captures n rs w hw a base,
    board_from_integral_span n (precision n rs) rs a⟩

/-- The computed finite precision already implies every higher-precision parity board. -/
theorem complete_stabilizes (n k : Nat) (rs : Rows) (a : Nat→Bool)
    (base : (completeBoard n rs).Holds a) : (board n k rs).Holds a :=
  board_from_integral_span n k rs a ((complete_span_exact n rs a).mp base)
theorem full_dyadic_projection (n : Nat) (rs : Rows) (a : Nat→Bool) :
    (completeBoard n rs).Holds a↔∀ k,∃ z,Matches z a∧∀ r∈rs,Holds n k r z := by
  constructor
  · intro base k
    exact (board_exact n k rs a).mp (complete_stabilizes n k rs a base)
  · intro all
    exact (board_exact n (precision n rs) rs a).mpr (all _)

#print axioms source_in_span
#print axioms combination_in_span
#print axioms half_in_span
#print axioms congruent_parity
#print axioms half_congruent
#print axioms tick_witnessed
#print axioms complete_span_exact
#print axioms complete_stabilizes
#print axioms full_dyadic_projection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision


