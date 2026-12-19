import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadic

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic

open Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open scoped BigOperators
set_option maxHeartbeats 3000000

structure State where
  precision : Nat
  remaining : List Nat
  data : Rows
  learned : Equations

def candidates (s : State) : List (Nat×Row) :=
  s.remaining.flatMap fun i=>s.data.map fun r=>(i,r)

def choose (s : State) : Option (Nat×Row) :=
  (candidates s).find? fun p=>coeff p.2 p.1%2==1

theorem choose_some (s : State) (p : Nat×Row) (h : choose s=some p) :
    p.1∈s.remaining∧p.2∈s.data∧coeff p.2 p.1%2=1 := by
  have mem := List.mem_of_find?_eq_some h
  obtain ⟨i,im,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp inside
  exact ⟨im,rm,beq_iff_eq.mp (List.find?_some (p:=fun p : Nat×Row=>coeff p.2 p.1%2==1) h)⟩

theorem choose_none (s : State) (h : choose s=none) (i : Nat) (im : i∈s.remaining)
    (r : Row) (rm : r∈s.data) : coeff r i%2=0 := by
  have mem : (i,r)∈candidates s := List.mem_flatMap.mpr ⟨i,im,List.mem_map_of_mem rm⟩
  have no := List.find?_eq_none.mp h _ mem
  have ne : coeff r i%2≠1 := fun eq=>no (by simp [eq])
  omega

def pivotStep (n : Nat) (s : State) (p : Nat×Row) : State :=
  ⟨s.precision,s.remaining.filter (fun j=>j != p.1),s.data.map (clear n s.precision p.1 p.2),equation n p.2::s.learned⟩

def halfStep (n : Nat) (s : State) : State :=
  ⟨s.precision-1,s.remaining,s.data.map (half n),s.learned⟩

def oddRhs (s : State) : Bool := s.data.any fun r=>r.2%2==1

def step (n : Nat) (s : State) : Option State :=
  if s.precision=0 then some s else
    match choose s with
    | some p=>some (pivotStep n s p)
    | none=>if oddRhs s then none else some (halfStep n s)

def Valid (n : Nat) (s : State) : Prop :=
  s.remaining⊆List.range n ∧ s.remaining.Nodup ∧
  ∀ r∈s.data,∀ i<n,i∉s.remaining → coeff r i=0

def Possible (n : Nat) (s : State) (a : Nat→Bool) : Prop :=
  s.learned.Holds a ∧ ∃ z,Matches z a ∧ ∀ r∈s.data,Holds n s.precision r z

def Semantics (n : Nat) (s : Option State) (a : Nat→Bool) : Prop :=
  s.elim False (fun state=>Possible n state a)

theorem no_odd (n : Nat) (s : State) (ok : Valid n s) (h : choose s=none) (r : Row) (rm : r∈s.data) :
    ∀ i<n,coeff r i%2=0 := by
  intro i hi
  by_cases im : i∈s.remaining
  · exact choose_none s h i im r rm
  · simp [ok.2.2 r rm i hi im]

theorem pivot_valid (n : Nat) (s : State) (p : Nat×Row) (ok : Valid n s) (h : choose s=some p) :
    Valid n (pivotStep n s p) := by
  obtain ⟨im,pm,_⟩ := choose_some s p h
  refine ⟨fun i hm=>ok.1 (List.filter_sublist.subset hm),ok.2.1.filter _,?_⟩
  intro r rm j hj gone
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
  rw [clear_coeff n s.precision p.1 p.2 old j hj]
  by_cases eq : j=p.1
  · subst j
    simp [mul_comm]
  · have oldGone : j∉s.remaining := by
      intro jm
      exact gone (List.mem_filter.mpr ⟨jm,bne_iff_ne.mpr eq⟩)
    simp [ok.2.2 _ om _ hj oldGone,ok.2.2 _ pm _ hj oldGone]

theorem half_valid (n : Nat) (s : State) (ok : Valid n s) : Valid n (halfStep n s) := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro r rm i hi gone
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
  rw [half_coeff n old i hi,ok.2.2 old om i hi gone]
  decide

theorem pivot_exact (n : Nat) (s : State) (p : Nat×Row) (ok : Valid n s) (pos : 0<s.precision)
    (h : choose s=some p) (a : Nat→Bool) :
    Possible n (pivotStep n s p) a↔Possible n s a := by
  obtain ⟨im,pm,odd⟩ := choose_some s p h
  have hi := List.mem_range.mp (ok.1 im)
  constructor
  · rintro ⟨board,z,matchZ,fit⟩
    have heads : (equation n p.2).Holds a ∧ s.learned.Holds a := by
      simpa only [pivotStep,AffineSystem.Holds,List.forall_mem_cons] using board
    obtain ⟨t,matchT,solved⟩ := repair n s.precision p.1 pos p.2 z a hi odd matchZ heads.1
    refine ⟨heads.2,Function.update z p.1 t,matchT,?_⟩
    intro r rm
    have prior := fit _ (List.mem_map_of_mem rm)
    have zero : coeff (clear n s.precision p.1 p.2 r) p.1=0 := by
      rw [clear_coeff n s.precision p.1 p.2 r p.1 hi]
      simp [mul_comm]
    have same := update_value n (clear n s.precision p.1 p.2 r) z p.1 hi t
    rw [zero,zero_mul,add_zero] at same
    have next : Holds n s.precision (clear n s.precision p.1 p.2 r) (Function.update z p.1 t) := by
      unfold Holds
      rw [same]
      exact prior
    exact (clear_exact n s.precision p.1 p.2 r _ odd solved).mp next
  · rintro ⟨board,z,matchZ,fit⟩
    have parity := (equation_exact n p.2 z a matchZ).mpr ((fit p.2 pm).of_dvd (two_dvd_modulus s.precision pos))
    refine ⟨?_,z,matchZ,?_⟩
    · simpa only [pivotStep,AffineSystem.Holds,List.forall_mem_cons] using And.intro parity board
    · intro r rm
      obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
      exact (clear_exact n s.precision p.1 p.2 old z odd (fit _ pm)).mpr (fit _ om)

theorem half_step_exact (n : Nat) (s : State) (ok : Valid n s) (pos : 0<s.precision)
    (h : choose s=none) (rhs : oddRhs s=false) (a : Nat→Bool) :
    Possible n (halfStep n s) a↔Possible n s a := by
  have rhsEven (r : Row) (rm : r∈s.data) : r.2%2=0 := by
    have no := (List.any_eq_false.mp rhs) r rm
    simp at no
    exact Int.emod_eq_zero_of_dvd no
  have kEq : s.precision=s.precision-1+1 := by omega
  constructor
  · rintro ⟨board,z,matchZ,fit⟩
    refine ⟨board,z,matchZ,?_⟩
    intro r rm
    have exactRow := half_exact n (s.precision-1) r z (no_odd n s ok h r rm) (rhsEven r rm)
    rw [←kEq] at exactRow
    exact exactRow.mpr (fit _ (List.mem_map_of_mem rm))
  · rintro ⟨board,z,matchZ,fit⟩
    refine ⟨board,z,matchZ,?_⟩
    intro r rm
    obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
    have exactRow := half_exact n (s.precision-1) old z (no_odd n s ok h old om) (rhsEven old om)
    rw [←kEq] at exactRow
    exact exactRow.mp (fit old om)

theorem step_exact (n : Nat) (s : State) (ok : Valid n s) (a : Nat→Bool) :
    Semantics n (step n s) a↔Possible n s a := by
  by_cases pos : s.precision=0
  · simp only [step,ite_eq_left pos]; rfl
  · cases h : choose s with
    | some p =>
      simp only [step,ite_eq_right pos,h]
      exact pivot_exact n s p ok (Nat.pos_of_ne_zero pos) h a
    | none =>
      cases bad : oddRhs s with
      | true =>
        simp only [step,ite_eq_right pos,h,bad,ite_true]
        change False ↔ Possible n s a
        refine ⟨False.elim,?_⟩
        rintro ⟨_,z,_,fit⟩
        obtain ⟨r,rm,odd⟩ := List.any_eq_true.mp bad
        exact odd_rhs_reject n s.precision r (Nat.pos_of_ne_zero pos) (no_odd n s ok h r rm)
          (beq_iff_eq.mp odd) z (fit r rm)
      | false =>
        simp only [step,ite_eq_right pos,h,bad,Bool.false_eq_true,ite_false]
        exact half_step_exact n s ok (Nat.pos_of_ne_zero pos) h bad a

def tick (n : Nat) (s : Option State) : Option State := s.bind (step n)

def WellFormed (n : Nat) (s : Option State) : Prop := s.elim True (Valid n)

def Done (s : Option State) : Prop := s.elim True (fun s=>s.precision=0)

def measure (s : Option State) : Nat := s.elim 0 (fun s=>s.precision+s.remaining.length)

theorem tick_exact (n : Nat) (s : Option State) (ok : WellFormed n s) (a : Nat→Bool) :
    Semantics n (tick n s) a↔Semantics n s a := by
  cases s with
  | none => rfl
  | some s => exact step_exact n s ok a

theorem tick_valid (n : Nat) (s : Option State) (ok : WellFormed n s) :
    WellFormed n (tick n s) := by
  cases s with
  | none => trivial
  | some s =>
    change WellFormed n (step n s)
    by_cases zero : s.precision=0
    · simpa only [step,ite_eq_left zero] using ok
    · cases h : choose s with
      | some p => rw [step,ite_eq_right zero,h]; exact pivot_valid n s p ok h
      | none =>
        cases bad : oddRhs s
        · simp only [step,ite_eq_right zero,h,bad,Bool.false_eq_true,ite_false]; exact half_valid n s ok
        · simp [step,zero,h,bad,WellFormed]

theorem tick_done (n : Nat) (s : Option State) (done : Done s) : tick n s=s := by
  cases s with
  | none => rfl
  | some s =>
    have h : s.precision=0 := done
    simp [tick,step,h]

theorem tick_decreases (n : Nat) (s : Option State) (ok : WellFormed n s) (active : ¬Done s) :
    measure (tick n s)<measure s := by
  cases s with
  | none => exact False.elim (active trivial)
  | some s =>
    have pos : s.precision≠0 := active
    cases h : choose s with
    | some p =>
      have im := (choose_some s p h).1
      have len : (s.remaining.filter (fun j=>j != p.1)).length<s.remaining.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨p.1,im,by simp⟩
      simp [tick,step,pos,h,measure,pivotStep]
      omega
    | none =>
      cases bad : oddRhs s <;> simp [tick,step,pos,h,bad,measure,halfStep] <;> omega

theorem iterate_valid (n : Nat) (s : Option State) (k : Nat) (ok : WellFormed n s) :
    WellFormed n ((tick n)^[k] s) := by
  induction k with
  | zero => exact ok
  | succ k ih => rw [Function.iterate_succ_apply']; exact tick_valid n _ ih

theorem iterate_exact (n : Nat) (s : Option State) (k : Nat) (ok : WellFormed n s) (a : Nat→Bool) :
    Semantics n ((tick n)^[k] s) a↔Semantics n s a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_exact n _ (iterate_valid n s k ok) a).trans ih

theorem fixed_iterate (n : Nat) (s : Option State) (k : Nat) (done : Done s) : (tick n)^[k] s=s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,tick_done n s done]

theorem iterate_done (n : Nat) (s : Option State) (k : Nat) (ok : WellFormed n s) (enough : measure s≤k) :
    Done ((tick n)^[k] s) := by
  induction k generalizing s with
  | zero =>
    cases s with
    | none => trivial
    | some s => simp [measure] at enough; exact enough.1
  | succ k ih =>
    by_cases done : Done s
    · rw [fixed_iterate n s (k+1) done]; exact done
    · have dec := tick_decreases n s ok done
      rw [Function.iterate_succ_apply]
      exact ih (tick n s) (tick_valid n s ok) (by omega)

def initial (n k : Nat) (rs : Rows) : State :=
  ⟨k,List.range n,rs.map (reduce n k),[]⟩

theorem initial_valid (n k : Nat) (rs : Rows) : Valid n (initial n k rs) := by
  refine ⟨fun _ h=>h,List.nodup_range,?_⟩
  intro r rm i hi no
  exact False.elim (no (List.mem_range.mpr hi))

def finish (n k : Nat) (rs : Rows) : Option State :=
  (tick n)^[n+k] (some (initial n k rs))

theorem finish_done (n k : Nat) (rs : Rows) : Done (finish n k rs) :=
  iterate_done n _ _ (initial_valid n k rs) (by simp [measure,initial,Nat.add_comm])

def board (n k : Nat) (rs : Rows) : Equations :=
  (finish n k rs).elim [⟨[],true⟩] State.learned

theorem board_exact (n k : Nat) (rs : Rows) (a : Nat→Bool) :
    (board n k rs).Holds a↔∃ z,Matches z a∧∀ r∈rs,Holds n k r z := by
  have eq := iterate_exact n (some (initial n k rs)) (n+k) (initial_valid n k rs) a
  change Semantics n (finish n k rs) a↔Possible n (initial n k rs) a at eq
  have start : Possible n (initial n k rs) a↔∃ z,Matches z a∧∀ r∈rs,Holds n k r z := by
    constructor
    · rintro ⟨_,z,matchZ,fit⟩
      exact ⟨z,matchZ,fun r rm=>(reduce_exact n k r z).mp (fit _ (List.mem_map_of_mem rm))⟩
    · rintro ⟨z,matchZ,fit⟩
      refine ⟨by simp [initial,AffineSystem.Holds],z,matchZ,?_⟩
      intro r rm
      obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
      exact (reduce_exact n k old z).mpr (fit old om)
  rw [←start,←eq]
  have done := finish_done n k rs
  cases h : finish n k rs with
  | none => simp [board,h,Semantics,AffineSystem.Holds,AffineEquation.Holds]
  | some s =>
    have zero : s.precision=0 := by simpa [h,Done] using done
    change (board n k rs).Holds a↔Possible n s a
    rw [board,h]
    constructor
    · intro fit
      refine ⟨fit,fun i=>PrimitiveModFour.truth (a i),fun _=>Int.ModEq.rfl,?_⟩
      intro r rm
      simp [Holds,zero,modulus,Int.ModEq]
    · exact And.left

#print axioms pivot_exact
#print axioms half_step_exact
#print axioms step_exact
#print axioms tick_decreases
#print axioms finish_done
#print axioms board_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic





