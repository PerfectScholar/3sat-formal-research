import ResidualGuardedParityDelayedSyndromeCNFBlock

/-! A reachable 3-SAT block where local affine pruning reaches an undecided fixed point. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cslib.Logic.PL

def twoBitContradiction : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(1,true)],[(0,false),(1,false)]]

private abbrev block := encode twoBitContradiction

theorem twoBitContradiction_unsat : ¬ twoBitContradiction.Satisfiable := by
  rintro ⟨a,sat⟩
  cases hx : a 0 <;> cases hy : a 1 <;> simp [twoBitContradiction,CNF.eval_cons,
    Clause.eval_cons,Literal.eval,hx,hy] at sat

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000 in
private theorem pruning_fixed : Target.prune block.1 block.2 = block.2 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000 in
private theorem probe_refuses : Target.probe block.1 block.2 = none := by decide

theorem twoBitContradiction_target_undecided : Target.probe block.1 (Target.close block.1 block.2) = none := by
  have stopped : ¬ Target.choices (Target.prune block.1 block.2) < Target.choices block.2 := by
    rw [pruning_fixed]
    exact Nat.lt_irrefl _
  rw [Target.close,dite_eq_right stopped]
  exact probe_refuses

theorem twoBitContradiction_checker_rejects : acceptsComponentRows block.1 block.2 = false :=
  Bool.eq_false_iff.mpr (fun yes => twoBitContradiction_unsat ((encoded_checker_exact _).mp yes))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.twoBitContradiction_target_undecided
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.twoBitContradiction_checker_rejects
