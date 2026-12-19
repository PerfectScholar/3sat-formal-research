import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

def RowBound (n k : Nat) (r : Row) : Prop :=
  r.1.length=n ∧ (∀ x∈r.1,0≤x ∧ x<modulus k) ∧ 0≤r.2 ∧ r.2<modulus k

def EqBound (n : Nat) (e : Eqn) : Prop := e.vars.length≤n ∧ ∀ x∈e.vars,x<n

def Bounded (n k m : Nat) (s : State) : Prop :=
  s.precision≤k ∧ s.remaining.length+s.learned.length≤n ∧ s.remaining⊆List.range n ∧
  s.data.length=m ∧ (∀ r∈s.data,RowBound n k r) ∧ ∀ e∈s.learned,EqBound n e

theorem modulus_mono {a b : Nat} (h : a≤b) : modulus a≤modulus b := by
  unfold modulus
  exact pow_le_pow_right₀ (by decide : (1:Int)≤2) h

theorem reduce_bounded (n a b : Nat) (r : Row) (h : a≤b) : RowBound n b (reduce n a r) := by
  refine ⟨by simp [reduce],?_,Int.emod_nonneg _ (modulus_positive a).ne',(Int.emod_lt_of_pos _ (modulus_positive a)).trans_le (modulus_mono h)⟩
  intro x xm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp xm
  exact ⟨Int.emod_nonneg _ (modulus_positive a).ne',(Int.emod_lt_of_pos _ (modulus_positive a)).trans_le (modulus_mono h)⟩

theorem half_bounded (n k : Nat) (r : Row) (fit : RowBound n k r) : RowBound n k (half n r) := by
  refine ⟨by simp [half],?_,?_,?_⟩
  · intro x xm
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp xm
    have hi : i<r.1.length := fit.1.symm ▸ List.mem_range.mp im
    have h := fit.2.1 _ (List.getElem_mem hi)
    rw [coeff,List.getD_eq_getElem _ _ hi]
    omega
  · change 0≤r.2/2
    have h := fit.2.2.1
    omega
  · change r.2/2<modulus k
    have h := fit.2.2
    omega

theorem equation_bounded (n : Nat) (r : Row) : EqBound n (equation n r) := by
  change ((TallyAffine.parityCore (vector n r)).map Prod.fst).length≤n ∧ _
  constructor
  · simp only [TallyAffine.parityCore,List.length_map]
    exact (List.length_filter_le _ _).trans_eq (by simp [vector])
  · intro x xm
    change x∈((TallyAffine.parityCore (vector n r)).map Prod.fst) at xm
    obtain ⟨p,pm,eq⟩ := List.mem_map.mp xm
    obtain ⟨w,wm,rfl⟩ := List.mem_map.mp pm
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp (List.mem_filter.mp wm).1
    exact eq ▸ List.mem_range.mp im

theorem initial_bounded (n k : Nat) (rs : Rows) : Bounded n k rs.length (initial n k rs) := by
  refine ⟨le_rfl,by simp [initial],fun _ h=>h,by simp [initial],?_,by simp [initial]⟩
  intro r rm
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp rm
  exact reduce_bounded n k k old le_rfl

theorem pivot_bounded (n k m : Nat) (s : State) (p : Nat×Row) (fit : Bounded n k m s) (h : choose s=some p) :
    Bounded n k m (pivotStep n s p) := by
  obtain ⟨kb,total,scope,rc,rfit,efit⟩ := fit
  have im := (choose_some s p h).1
  have dec : (s.remaining.filter (fun j=>j != p.1)).length<s.remaining.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p.1,im,by simp⟩
  refine ⟨kb,?_,fun i seen=>scope (List.mem_filter.mp seen).1,by simpa [pivotStep] using rc,?_,?_⟩
  · simp only [pivotStep,List.length_cons]
    omega
  · intro r rm
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp rm
    exact reduce_bounded n s.precision k (mixed n p.1 p.2 old) kb
  · intro e em
    rcases List.mem_cons.mp em with rfl|old
    · exact equation_bounded n p.2
    · exact efit _ old

theorem half_step_bounded (n k m : Nat) (s : State) (fit : Bounded n k m s) :
    Bounded n k m (halfStep n s) := by
  obtain ⟨kb,total,scope,rc,rfit,efit⟩ := fit
  refine ⟨(Nat.sub_le _ _).trans kb,total,scope,by simpa [halfStep] using rc,?_,efit⟩
  intro r rm
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
  exact half_bounded n k old (rfit old om)

def BoundedOption (n k m : Nat) (s : Option State) : Prop := s.elim True (Bounded n k m)

theorem tick_bounded (n k m : Nat) (s : Option State) (fit : BoundedOption n k m s) :
    BoundedOption n k m (tick n s) := by
  cases s with
  | none => trivial
  | some s =>
    change BoundedOption n k m (step n s)
    by_cases zero : s.precision=0
    · rw [step,ite_eq_left zero]; exact fit
    · cases h : choose s with
      | some p => rw [step,ite_eq_right zero,h]; exact pivot_bounded n k m s p fit h
      | none =>
        cases bad : oddRhs s
        · simp only [step,ite_eq_right zero,h,bad,Bool.false_eq_true,ite_false]; exact half_step_bounded n k m s fit
        · simp [step,zero,h,bad,BoundedOption]

theorem iterate_bounded (n k : Nat) (rs : Rows) (j : Nat) :
    BoundedOption n k rs.length ((tick n)^[j] (some (initial n k rs))) := by
  induction j with
  | zero => exact initial_bounded n k rs
  | succ j ih => rw [Function.iterate_succ_apply']; exact tick_bounded _ _ _ _ ih

#print axioms iterate_bounded
