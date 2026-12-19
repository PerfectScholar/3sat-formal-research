import ResidualGuardedParityDelayedSyndromeParallel
import ResidualAffineClauseVolume

/-! A prescribed translation of an affine union can encode failure of 3-SAT. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)

def put (a : Assignment) (b : Bool) : Assignment := fun i => if i=0 then b else a (i-1)

@[simp] theorem put_zero (a : Assignment) (b : Bool) : put a b 0 = b := rfl

@[simp] theorem put_succ (a : Assignment) (b : Bool) (i : Nat) : put a b (i+1) = a i := by
  simp [put]

def refuteLiteral (l : Literal Nat) : Literal Nat := (l.1+1,!l.2)

def refuteClause (c : Clause Nat) : Equations := pin (0,true)::c.map (pin ∘ refuteLiteral)

def encode (f : CNF Nat) : Factor :=
  (0::f.flatMap (fun c => c.map (fun l => l.1+1)),[pin (0,false)]::f.map refuteClause)

def UnitPeriod (f : Factor) : Prop := ∀ a, Local f (put a false) ↔ Local f (put a true)

def flip (a : Assignment) : Assignment := fun i => if i=0 then !a i else a i

theorem unitPeriod_iff_flip (f : Factor) : UnitPeriod f ↔ ∀ a, Local f a ↔ Local f (flip a) := by
  constructor
  · intro h a
    let rest : Assignment := fun i => a (i+1)
    have putBack : put rest (a 0) = a := by funext i; cases i <;> simp [rest]
    have putFlip : put rest (!(a 0)) = flip a := by funext i; cases i <;> simp [rest,flip]
    suffices Local f (put rest (a 0)) ↔ Local f (put rest (!(a 0))) by
      simpa only [putBack,putFlip] using this
    cases a 0
    · exact h rest
    · exact (h rest).symm
  · intro h a
    have changeBit : flip (put a false) = put a true := by funext i; cases i <;> simp [flip]
    simpa only [changeBit] using h (put a false)

private theorem refutation_exact (c : Clause Nat) (a : Assignment) :
    (refuteClause c).Holds (put a true) ↔ c.eval a = false := by
  have bit (u v : Bool) : u = !v ↔ ¬ u=v := by cases u <;> cases v <;> decide
  rw [refuteClause,AffineClauseVolume.cons_holds]
  simp only [put_zero,true_and,AffineSystem.Holds,List.forall_mem_map,Function.comp_apply,
    AffineClauseVolume.pin_holds,refuteLiteral,put_succ,bit,Bool.eq_false_iff]
  change (∀ l ∈ c, a l.1 ≠ l.2) ↔ ¬ c.eval a = true
  rw [Clause.eval_eq_true_iff]
  simp only [not_exists,not_and]

theorem left_universal (f : CNF Nat) (a : Assignment) : Local (encode f) (put a false) := by
  exact ⟨_,List.mem_cons_self,(AffineClauseVolume.cons_holds _ _).mpr ⟨rfl,by simp [AffineSystem.Holds]⟩⟩

theorem right_falsified (f : CNF Nat) (a : Assignment) :
    Local (encode f) (put a true) ↔ ∃ c ∈ f, c.eval a = false := by
  simp only [Local,encode,List.mem_cons]
  constructor
  · rintro ⟨S,rfl | someClause,sat⟩
    · exact Bool.noConfusion ((AffineClauseVolume.cons_holds _ _).mp sat).1
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp someClause
      exact ⟨c,hc,(refutation_exact c a).mp sat⟩
  · rintro ⟨c,hc,falseAt⟩
    exact ⟨refuteClause c,.inr (List.mem_map_of_mem hc),(refutation_exact c a).mpr falseAt⟩

theorem period_exact (f : CNF Nat) : UnitPeriod (encode f) ↔ ¬ f.Satisfiable := by
  constructor
  · rintro period ⟨a,yes⟩
    obtain ⟨c,hc,wrong⟩ := (right_falsified f a).mp ((period a).mp (left_universal f a))
    exact Bool.noConfusion (wrong.symm.trans ((CNF.eval_eq_true_iff ..).mp yes c hc))
  · intro no a
    refine ⟨fun _ => (right_falsified f a).mpr ?_,fun _ => left_universal f a⟩
    by_contra none
    apply no
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun c hc => ?_⟩
    cases v : c.eval a with
    | true => rfl
    | false => exact (none ⟨c,hc,v⟩).elim

theorem encode_scoped (f : CNF Nat) : Scoped (encode f) := by
  intro S hS e he v hv
  simp only [encode,List.mem_cons] at hS
  rcases hS with rfl | clause
  · obtain rfl := List.mem_singleton.mp he
    have zero : v = 0 := List.mem_singleton.mp hv
    simp only [encode,zero,List.mem_cons,true_or]
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp clause
    rcases List.mem_cons.mp he with rfl | used
    · have zero : v = 0 := List.mem_singleton.mp hv
      simp only [encode,zero,List.mem_cons,true_or]
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
      have atVar : v = l.1+1 := List.mem_singleton.mp hv
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,atVar ▸ List.mem_map_of_mem hl⟩)

theorem encode_width (f : CNF Nat) (n : Nat) (width : ∀ c ∈ f, c.length ≤ n) :
    ∀ S ∈ (encode f).2, S.length ≤ n+1 ∧ ∀ e ∈ S, e.vars.length = 1 := by
  intro S hS
  simp only [encode,List.mem_cons] at hS
  rcases hS with rfl | clause
  · simp [pin]
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp clause
    refine ⟨by simpa [refuteClause] using Nat.succ_le_succ (width c hc),?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | used
    · rfl
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
      rfl

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier.unitPeriod_iff_flip
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier.period_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier.encode_scoped
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier.encode_width
