import ResidualPhaseChoiceNative
import ResidualPhaseGateDecision

/-! Evaluate the remaining free names using the shared binding evaluator. -/
namespace CanonicalResidual.PhaseJoin.Choice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryTable (Sample samples assignment)

def compiledSample (p : Network × Sample) : Bool :=
  eval p.1 (assignment (Gate.fillSample (discover p.1,p.2)))

theorem compiledSample_exact (p : Network × Sample) : compiledSample p = true ↔
    ∃ b : Nat → Bool, (∀ v, v ∉ Gate.writes (discover p.1) → b v = assignment p.2 v) ∧ eval p.1 b = true := by
  rw [compiledSample,Gate.fillSample_exact]
  exact residual_exact (discover_ordered p.1) (fun _ => discover_certified) (assignment p.2)

theorem compiledSample_poly : ComputableInPolyTime compiledSample Gate.encInput encBool := by
  let net := fst encNetwork Gate.encSample
  let seed := snd encNetwork Gate.encSample
  exact eval_poly.comp' (net.prod (Gate.fillSample_native.1.comp' ((discover_poly.comp net).prod seed)))

abbrev remaining := Gate.unresolved discover

theorem mem_remaining {net : Network} {v : Nat} :
    v ∈ remaining net ↔ v ∈ Bucket.names net ∧ v ∉ Gate.writes (discover net) := Gate.mem_unresolved

def solve (k : Nat) (net : Network) : Option Bool :=
  if (remaining net).length ≤ k then
    some ((samples k (remaining net)).any fun s => compiledSample (net,s))
  else none

theorem solve_exact {k : Nat} {net : Network} {answer : Bool} (found : solve k net = some answer) :
    answer = true ↔ Alias.Sat net := Gate.solveWith_exact (fun net s => compiledSample_exact (net,s)) found

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encNetwork (encOption encBool) :=
  Gate.solveWith_poly discover_poly compiledSample_poly k

def solveCNF (k : Nat) (f : CNF Nat) : Option Bool := solve k (Alias.ofCNF f)

theorem solveCNF_exact {k : Nat} {f : CNF Nat} {answer : Bool} (found : solveCNF k f = some answer) :
    answer = true ↔ ∃ a : Nat → Bool, f.eval a = true :=
  (solve_exact found).trans (exists_congr (Alias.ofCNF_eval f))

theorem solveCNF_poly (k : Nat) : ComputableInPolyTime (solveCNF k) encCNF (encOption encBool) :=
  (solve_poly k).comp Alias.ofCNF_poly

end CanonicalResidual.PhaseJoin.Choice

#print axioms CanonicalResidual.PhaseJoin.Choice.compiledSample_exact
#print axioms CanonicalResidual.PhaseJoin.Choice.solveCNF_exact
#print axioms CanonicalResidual.PhaseJoin.Choice.solveCNF_poly
