import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodLearnNative
import ResidualGuardedParityDelayedSyndromeCompactMinimal

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
set_option maxHeartbeats 2400000

def Full (g : Equations) : Prop :=
  ∀ bits : List Bool,bits.length=g.length→∃ a : Nat→Bool,evaluations g a=bits

def Scoped (r : TallyRow) (g : Equations) : Prop :=
  ∀ e∈g,e.vars.Nodup ∧ e.vars⊆TallyProject.names r.1

def Sound (r : TallyRow) (g : Equations) : Prop :=
  ∀ m : Mask, Stable r m → g.Holds m.contains

def Good (r : TallyRow) (g : Equations) : Prop :=
  Homogeneous g ∧ Full g ∧ Scoped r g ∧ Sound r g

theorem good_empty (r : TallyRow) : Good r [] := by
  refine ⟨fun _ h=>False.elim (List.not_mem_nil h),?_,fun _ h=>False.elim (List.not_mem_nil h),fun _ _ _ h=>False.elim (List.not_mem_nil h)⟩
  intro bits length
  have empty : bits=[] := List.length_eq_zero_iff.mp length
  subst bits
  exact ⟨fun _=>false,rfl⟩

theorem homogeneous_rhs (g : Equations) (zero : Homogeneous g) (e : Eqn) (em : e∈g) : e.rhs=false := by
  have fit := zero e em
  have sumZero (ns : List Nat) : (ns.map fun _=>false).sum=false := by
    induction ns with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.sum_cons,ih]; rfl
  exact fit.symm.trans (sumZero e.vars)

theorem full_cons (g : Equations) (f : Mask) (zero : Homogeneous g) (full : Full g)
    (w : Mask) (prior : g.Holds w.contains) (excluded : ¬(equation f).Holds w.contains) :
    Full (equation f::g) := by
  have one : linear f w.contains=true := by
    cases h : linear f w.contains with
    | false => exact False.elim (excluded h)
    | true => rfl
  intro bits length
  cases bits with
  | nil => simp at length
  | cons b bs =>
    obtain ⟨a,reads⟩ := full bs (Nat.succ.inj length)
    by_cases yes : linear f a=b
    · exact ⟨a,by simp only [evaluations,List.map_cons,List.cons.injEq]; exact ⟨yes,reads⟩⟩
    · let c := Quotient.shift a w.contains
      have old : evaluations g c=evaluations g a := by
        unfold evaluations
        apply List.map_congr_left
        intro e em
        have z : linear e.vars w.contains=false := (prior e em).trans (homogeneous_rhs g zero e em)
        rw [Quotient.linear_shift,z,show (false:Bool)=0 from rfl,add_zero]
      have head : linear f c=b := by
        unfold c
        rw [Quotient.linear_shift,one]
        cases h : linear f a <;> cases b <;> simp_all <;> decide
      exact ⟨c,by simp only [evaluations,List.map_cons,List.cons.injEq]; exact ⟨head,old.trans reads⟩⟩

theorem good_step (cap : Nat) (r : TallyRow) (g : Equations) (valid : TallyProject.Valid cap r)
    (before : Good r g) : Good r (step cap r g) := by
  obtain ⟨zero,full,scope,sound⟩ := before
  cases found : offer cap r g with
  | none => simpa [step,found] using (show Good r g from ⟨zero,full,scope,sound⟩)
  | some f =>
    obtain ⟨⟨m,fit,fail⟩,necessary,within,unique⟩ := offer_some cap r g valid zero f found
    rw [step,found]
    refine ⟨?_,full_cons g f zero full m fit fail,?_,?_⟩
    · intro e em
      rcases List.mem_cons.mp em with rfl|old
      · have z (xs : List Nat) : (xs.map fun _=>false).sum=false := by
          induction xs with
          | nil => rfl
          | cons x xs ih => rw [List.map_cons,List.sum_cons,ih]; rfl
        exact z f
      · exact zero e old
    · intro e em
      rcases List.mem_cons.mp em with rfl|old
      · exact ⟨unique,within⟩
      · exact scope e old
    · intro m stable e em
      rcases List.mem_cons.mp em with rfl|old
      · exact necessary m stable
      · exact sound m stable e old

def units (r : TallyRow) : Equations := (TallyProject.names r.1).map fun v=>equation [v]

theorem good_length (r : TallyRow) (g : Equations) (good : Good r g) : g.length≤r.1.length := by
  obtain ⟨zero,full,scope,_⟩ := good
  have minimal := GuardBasis.rowMinimal_of_realizes g zero full
  have zeroUnits : (units r).Holds (fun _=>false) := by
    intro e em
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp em
    rfl
  have recovers (a : Nat→Bool) (pins : (units r).Holds a) : g.Holds a := by
    intro e em
    have all (v : Nat) (vm : v∈e.vars) : a v=false := by
      have h := pins (equation [v]) (List.mem_map_of_mem ((scope e em).2 vm))
      change a v+false=false at h
      simpa only [show (false:Bool)=0 from rfl,add_zero] using h
    have same : e.vars.map a=e.vars.map (fun _=>false) := List.map_congr_left all
    unfold AffineEquation.Holds
    rw [same]
    exact zero e em
  have bound := GuardBasis.minimal_rows_ge_of_linear_pullback minimal zero zeroUnits id
    (fun _ _=>rfl) recovers
  simpa [units,TallyProject.names] using bound

theorem step_length (cap : Nat) (r : TallyRow) (g : Equations) :
    (step cap r g).length≤g.length+1 := by
  cases found : offer cap r g <;> simp [step,found]

theorem progress_length (cap : Nat) (r : TallyRow) (g : Equations) (diff : step cap r g≠g) :
    (step cap r g).length=g.length+1 := by
  cases found : offer cap r g with
  | none => exact False.elim (diff (by simp [step,found]))
  | some _ => simp [step,found]

theorem iterate_good (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (n : Nat) (g : Equations)
    (good : Good r g) : Good r ((step cap r)^[n] g) := by
  induction n with
  | zero => exact good
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact good_step cap r _ valid ih

theorem fixed_after (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (n : Nat) (g : Equations)
    (good : Good r g) (room : r.1.length<g.length+n) :
    step cap r ((step cap r)^[n] g)= (step cap r)^[n] g := by
  induction n generalizing g with
  | zero => have size := good_length r g good; omega
  | succ n ih =>
    by_cases same : step cap r g=g
    · rw [Function.iterate_fixed same]; exact same
    · have size := progress_length cap r g same
      rw [Function.iterate_succ_apply]
      exact ih _ (good_step cap r g valid good) (by omega)

def close (cap : Nat) (r : TallyRow) : Equations := (step cap r)^[r.1.length+1] []

theorem close_good (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) : Good r (close cap r) :=
  iterate_good cap r valid _ [] (good_empty r)

theorem close_fixed (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) :
    step cap r (close cap r)=close cap r := fixed_after cap r valid _ [] (good_empty r) (by simp)

theorem close_exact (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (m : Mask) :
    (close cap r).Holds m.contains↔Stable r m := by
  have good := close_good cap r valid
  have fixed := close_fixed cap r valid
  constructor
  · intro fit
    have none : offer cap r (close cap r)=none := by
      cases h : offer cap r (close cap r) with
      | none => rfl
      | some f =>
        have length : (step cap r (close cap r)).length=(close cap r).length+1 := by simp [step,h]
        rw [fixed] at length
        omega
    exact offer_none cap r _ valid good.1 none m fit
  · exact good.2.2.2 m

theorem close_length (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) :
    (close cap r).length≤r.1.length := good_length r _ (close_good cap r valid)

#print axioms full_cons
#print axioms good_step
#print axioms good_length
#print axioms close_fixed
#print axioms close_exact
#print axioms close_length

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn

