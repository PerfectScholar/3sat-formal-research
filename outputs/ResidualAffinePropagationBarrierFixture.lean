import ResidualAffinePropagationBarrierNative

namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineDenialFusion (Query)
open AffineClauseLearning (pin)
open AffineClauseVolume (deny opposite)
open AffineCollectiveFusion (active restricted)

private theorem live_on_false_slice {q : Query} (fresh : Fresh q) {c : Clause Nat} (hc : c ∈ q.2)
    (allLive : active (q.1,c) = c) : active (deny guard ++ q.1,(0,true)::c) = c := by
  let allowed (l : Literal Nat) : Bool := !AffineWidthTwo.implies (deny guard ++ q.1,pin (opposite l))
  have guardFalse : allowed (0,true) = false := by
    have forced : AffineWidthTwo.implies (deny guard ++ q.1,pin (opposite (0,true))) = true :=
      (AffineWidthTwo.implies_exact _ _).mpr fun a ha => ha _ List.mem_cons_self
    simp [allowed,forced]
  change ((0,true)::c).filter allowed = c
  rw [List.filter_cons]
  simp only [guardFalse,Bool.false_eq_true,ite_false]
  apply List.filter_eq_self.mpr
  intro l hl
  have belongs : l ∈ active (q.1,c) := allLive.symm ▸ hl
  have feasible := (List.mem_filter.mp belongs).2
  rw [Bool.not_eq_true',Bool.eq_false_iff] at feasible
  have witness : ¬ ∀ a : Assignment, q.1.Holds a → (pin (opposite l)).Holds a :=
    (not_congr (AffineWidthTwo.implies_exact _ _)).mp feasible
  push Not at witness
  obtain ⟨a,ha,notOpposite⟩ := witness
  let b := setGuard false a
  have qModel := (setGuard_board fresh a false).mpr ha
  have guardOff : guard.eval b = false := by simp [guard,b,setGuard,Clause.eval_cons,Literal.eval]
  have bModel : (deny guard ++ q.1).Holds b := by
    simp only [AffineSystem.Holds,List.forall_mem_append]
    exact ⟨(AffineClauseVolume.deny_exact _ _).mpr guardOff,qModel⟩
  have reads : b l.1 = a l.1 := by simp [b,setGuard,fresh.2 c hc l hl]
  change (!AffineWidthTwo.implies (deny guard ++ q.1,pin (opposite l))) = true
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro forced
  apply notOpposite
  have hit := (AffineWidthTwo.implies_exact _ _).mp forced b bModel
  rw [AffineClauseVolume.pin_holds] at hit ⊢
  change b l.1 = !l.2 at hit
  change a l.1 = !l.2
  exact reads.symm.trans hit

theorem guarded_false_slice_fixed (f : CNF Nat) :
    AffineUnitPropagation.step (restricted (guarded (prepare f),guard)) = restricted (guarded (prepare f),guard) := by
  by_cases h : admissible f = true
  · rw [prepare,ite_eq_left h]
    apply fixed_of_no_units
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨len,live⟩ := (widths_and_live f).2 d hd
    change 2 ≤ (active (deny guard ++ (encode f).1,(0,true)::d)).length
    rw [live_on_false_slice (encode_fresh f) hd live,len]
  · rw [prepare,ite_eq_right h]
    decide +kernel

theorem propagated_guard_declines (f : CNF Nat) : AffineUnitPropagation.fuses (guarded (prepare f),guard) = false := by
  let slice := restricted (guarded (prepare f),guard)
  have live : XORSAT.Satisfiable slice.1 := by
    obtain ⟨a,ha⟩ := (prepare_fixed f).board
    let b := setGuard false a
    have old := (setGuard_board (prepare_fixed f).fresh a false).mpr ha
    have off : guard.eval b = false := by simp [guard,b,setGuard,Clause.eval_cons,Literal.eval]
    refine ⟨b,?_⟩
    change (deny guard ++ (prepare f).1).Holds b
    simp only [AffineSystem.Holds,List.forall_mem_append]
    exact ⟨(AffineClauseVolume.deny_exact _ _).mpr off,old⟩
  have normalized : AffineUnitPropagation.normalize slice = slice := by
    exact Function.iterate_fixed (guarded_false_slice_fixed f) slice.2.length
  have refutes : AffineUnitPropagation.refute slice = false := by
    simp [AffineUnitPropagation.refute,normalized,(XORSAT.solve_eq_true_iff _).mpr live]
  simp [AffineUnitPropagation.fuses,show AffineUnitPropagation.refute (restricted (guarded (prepare f),guard)) = false from refutes]

private def shortSat : CNF Nat := [[(0,true)],[(0,false),(1,true)]]
private def shortUnsat : CNF Nat := [[(0,true)],[(0,false)]]

theorem fixtures :
    AffineUnitPropagation.step (prepare shortSat) = prepare shortSat ∧
      XORSAT.solve (prepare shortUnsat).1 = true ∧
      AffineUnitPropagation.step (prepare shortUnsat) = prepare shortUnsat ∧
      AffineUnitPropagation.step (prepare [[]]) = bad := by decide +kernel

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.guarded_false_slice_fixed
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.propagated_guard_declines
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.fixtures
