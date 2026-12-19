import ResidualConsequenceClosure
import ResidualAffineScopeBoundary

/-! Examples of newly covered supports and consequences obtained by affine implication. -/
namespace CanonicalResidual.ConsequenceClosure

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (certifies)

private theorem offered_of_all (f : CNF Nat) (r : Clause Nat) (width : r.length ≤ 3)
    (h : r.all (fun l => decide (l.1 ∈ f.distinctVars)) = true) : r ∈ (prepare f).2.1 :=
  row_offered width fun l hl => of_decide_eq_true (List.all_eq_true.mp h l hl)

theorem hidden_pair_learned :
    [(0,false),(1,true)] ∈ atRound (prepare AffineScopes.hidden) 1 ∧
    [(0,true),(1,false)] ∈ atRound (prepare AffineScopes.hidden) 1 := by
  rw [atRound_succ]
  constructor <;> apply step_probed
  all_goals first | apply offered_of_all <;> decide | decide

/-- Two three-step parity chains with shared inputs and an equal starting value. -/
def twinChains : XORSAT.System :=
  [⟨[0,7,1],false⟩,⟨[1,8,2],false⟩,⟨[2,9,3],false⟩,
   ⟨[0,7,4],false⟩,⟨[4,8,5],false⟩,⟨[5,9,6],false⟩]

def twinInput : CNF Nat := twinChains.flatMap fun e => AffineScopes.clauses e.vars e.rhs

def terminalClause : Clause Nat := [(3,false),(6,true)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem terminal_probe_fails : certifies twinInput terminalClause = false := by decide

set_option maxRecDepth 16000 in
theorem terminal_follows_from_equations : affineImplies twinChains terminalClause = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem twin_inferred : twinChains ⊆ inferred (prepare twinInput).2.2 (twinInput ++ []) := by
  have all : twinChains.all (fun e => decide (e.vars.length ≤ 3) &&
      e.vars.all (fun v => decide (v ∈ twinInput.distinctVars)) &&
      AffineScopes.checked (twinInput ++ []) e) = true := by decide
  intro e he
  obtain ⟨shape,proof⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all e he)
  obtain ⟨small,support⟩ := Bool.and_eq_true_iff.mp shape
  exact List.mem_filter.mpr ⟨equation_offered (of_decide_eq_true small)
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp support v hv)), proof⟩

theorem terminal_learned_by_affine_step : terminalClause ∈ atRound (prepare twinInput) 1 := by
  rw [atRound_succ]
  apply step_affine
  · exact offered_of_all twinInput terminalClause (by decide) (by decide)
  · exact affineImplies_mono twin_inferred terminal_follows_from_equations

end CanonicalResidual.ConsequenceClosure

#print axioms CanonicalResidual.ConsequenceClosure.hidden_pair_learned
#print axioms CanonicalResidual.ConsequenceClosure.terminal_probe_fails
#print axioms CanonicalResidual.ConsequenceClosure.terminal_learned_by_affine_step
