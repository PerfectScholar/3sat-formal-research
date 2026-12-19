import ResidualAffineCoverAliasContactClosure

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Closure

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 9000
set_option maxHeartbeats 900000

def Simple (f : CNF Nat) : Prop :=
  ∀ r ∈ f,r.length = 3 ∧ (r.map Prod.fst).Nodup

theorem advance_simple {f : CNF Nat} (simple : Simple f) : Simple (advance f) := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact simple r old
  · have learned := (mem_fresh.mp new).1
    exact ⟨learned_width learned,learned_distinct learned⟩

theorem close_simple {f : CNF Nat} (simple : Simple f) : Simple (close f) := by
  rw [close_iterate]
  generalize quota f = n
  induction n with
  | zero => exact simple
  | succ n ih => rw [Function.iterate_succ_apply']; exact advance_simple ih

private theorem no_tautology {r : Clause Nat} (unique : (r.map Prod.fst).Nodup) :
    SignedPropagationSubstitution.tautology r = false := by
  apply Bool.eq_false_iff.mpr
  intro present
  obtain ⟨l,hl,flip⟩ := List.any_eq_true.mp present
  have flipped := List.contains_iff_mem.mp flip
  have equal : PropagationRepair.opposite l = l :=
    List.inj_on_of_nodup_map unique flipped hl rfl
  rcases l with ⟨v,b⟩
  cases b <;> simp [PropagationRepair.opposite] at equal

theorem zero_pin_trial_open {f : CNF Nat} (simple : Simple f) : trial (f,[]) = false := by
  have closeEq : LinearFuel.close f = f :=
    (LinearFuel.close_eq f).trans (Saturation.close_of_fixed (Saturation.fixed_without_short_rows
      (fun r hr => by rw [(simple r hr).1]; decide)
      (fun r hr => List.Nodup.of_map Prod.fst (simple r hr).2)
      (fun r hr => no_tautology (simple r hr).2)))
  have empty : SourceTorso.binaryRows f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    have spec := SourceTorso.mem_binary.mp hr
    rw [(simple r spec.1).1] at spec
    omega
  have accept : TwoSAT.solve ([] : CNF Nat) = true := by decide +kernel
  change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close f))) = false
  rw [closeEq,empty,accept]
  rfl

theorem saturated_zero_pin_trial_open {f : CNF Nat} (simple : Simple f) :
    trial (close f,[]) = false :=
  zero_pin_trial_open (close_simple simple)

private def cube : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

private theorem cube_simple : Simple cube := by
  unfold Simple
  decide +kernel

private theorem cube_unsat : ¬ cube.Satisfiable := by
  rintro ⟨a,ha⟩
  have missing : ([(0,!(a 0)),(1,!(a 1)),(2,!(a 2))] : Clause Nat) ∈ cube := by
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> decide +kernel
  have fail := (CNF.eval_eq_true_iff ..).mp ha _ missing
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [h0,h1,h2,Clause.eval_cons,Literal.eval] at fail

theorem unsatisfiable_terminal_left_open :
    ∃ f : CNF Nat,Simple f ∧ ¬ f.Satisfiable ∧ advance f = f ∧ trial (f,[]) = false := by
  refine ⟨close cube,close_simple cube_simple,?_,close_fixed cube,saturated_zero_pin_trial_open cube_simple⟩
  rintro ⟨a,ha⟩
  have valid : cube.eval a = true := (close_eval cube a).symm.trans ha
  exact cube_unsat ⟨a,valid⟩

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Closure
