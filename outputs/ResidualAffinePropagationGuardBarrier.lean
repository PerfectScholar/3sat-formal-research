import ResidualAffinePropagationBarrier

/-! A fresh positive guard gives a known model but leaves the hard decision on its false slice. -/
namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineDenialFusion (Query)

def Fresh (q : Query) : Prop :=
  (∀ e ∈ q.1, 0 ∉ e.vars) ∧ ∀ c ∈ q.2, ∀ l ∈ c, l.1 ≠ 0

theorem encode_fresh (f : CNF Nat) : Fresh (encode f) := by
  constructor
  · intro e he hit
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with h | h | h <;> unfold selector at h <;> omega
  · intro c hc l hl
    obtain ⟨p,_,member⟩ := List.mem_flatMap.mp hc
    simp only [links,List.mem_cons,List.not_mem_nil,or_false] at member
    have each (k : Nat) (l : Literal Nat) (hl : l ∈ link p k) : l.1 ≠ 0 := by
      simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · unfold selector; omega
      · unfold lifted original; omega
    rcases member with rfl | rfl | rfl <;> exact each _ _ hl

def bad : Query := ([],[[(4,true),(8,true)],[(4,false),(8,true)],[(4,true),(8,false)],[(4,false),(8,false)]])

theorem bad_unsat : ¬ AffineClauseVolume.Satisfiable bad := by
  rintro ⟨a,_,h⟩
  cases x : a 4 <;> cases y : a 8 <;> simp [bad,x,y] at h

theorem bad_fixed : AffineUnitPropagation.step bad = bad := by decide +kernel

theorem bad_fresh : Fresh bad := by
  simp [Fresh,bad]
  constructor <;> intro a <;> constructor <;> omega

def guard : Clause Nat := [(0,true)]

def guarded (q : Query) : Query := (q.1,q.2.map ((0,true)::·))

def setGuard (b : Bool) (a : Assignment) : Assignment := fun v => if v = 0 then b else a v

theorem setGuard_board {q : Query} (fresh : Fresh q) (a : Assignment) (b : Bool) :
    q.1.Holds (setGuard b a) ↔ q.1.Holds a := by
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  unfold AffineEquation.Holds
  rw [List.map_congr_left (g := a) (fun v hv => by
    have nonzero : v ≠ 0 := fun eq => fresh.1 e he (eq ▸ hv)
    simp [setGuard,nonzero])]

theorem setGuard_cnf {q : Query} (fresh : Fresh q) (a : Assignment) (b : Bool) :
    q.2.eval (setGuard b a) = q.2.eval a := by
  apply CNF.eval_congr
  intro v used
  obtain ⟨c,hc,sign,hl⟩ := CNF.mem_vars.mp used
  have nonzero : v ≠ 0 := fresh.2 c hc (v,sign) hl
  simp [setGuard,nonzero]

theorem guarded_eval (q : Query) (a : Assignment) : (guarded q).2.eval a = (a 0 || q.2.eval a) := by
  apply Bool.eq_iff_iff.mpr
  change CNF.eval a (q.2.map ((0,true)::·)) = true ↔ (a 0 || q.2.eval a) = true
  rw [CNF.eval_map_eq_true_iff]
  cases h : a 0 <;> simp [Clause.eval_cons,Literal.eval,h,CNF.eval_eq_true_iff]

def ExactGuard (q : Query) : Prop := ∀ a : Assignment, q.1.Holds a → guard.eval a = q.2.eval a

theorem exact_guard_iff {q : Query} (fresh : Fresh q) : ExactGuard (guarded q) ↔ ¬ AffineClauseVolume.Satisfiable q := by
  constructor
  · rintro exactOnBoard ⟨a,hF,hC⟩
    let b := setGuard false a
    have f : (guarded q).1.Holds b := (setGuard_board fresh _ _).mpr hF
    have eq := exactOnBoard b f
    rw [guarded_eval,setGuard_cnf fresh,hC] at eq
    change false = true at eq
    exact Bool.noConfusion eq
  · intro no a board
    have lacks : q.2.eval a = false := by
      apply Bool.eq_false_iff.mpr
      exact fun yes => no ⟨a,board,yes⟩
    rw [guarded_eval,lacks]
    cases h : a 0 <;> simp [guard,Clause.eval_cons,Literal.eval,h]

theorem guarded_satisfiable {q : Query} (fresh : Fresh q) (live : XORSAT.Satisfiable q.1) :
    AffineClauseVolume.Satisfiable (guarded q) := by
  obtain ⟨a,ha⟩ := live
  refine ⟨setGuard true a,(setGuard_board fresh a true).mpr ha,?_⟩
  rw [guarded_eval]
  rfl

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.exact_guard_iff
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.guarded_satisfiable
