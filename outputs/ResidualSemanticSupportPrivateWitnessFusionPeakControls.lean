import ResidualSemanticSupportPrivateWitnessFusionPeakNative
import ResidualNAEClosureFixtures

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Controls

open Cslib.Logic.PL
open Join (Board)
open Peak

set_option maxHeartbeats 1750000
set_option maxRecDepth 19500

def full : Board := Sparse.run (Join.fromCNF NAE.fano)
def missing : Board := Sparse.run (Join.fromCNF (NAE.fano.drop 2))

def describe (ts : Board) : Nat × Option (Nat × Nat) :=
  (bits ts,(start ts).map (fun p => (bits p.1,bits p.2)))

def greedyPeak (ts : Board) : Nat :=
  ((List.range (ts.length+1)).map (fun i => bits ((advance (2*bits ts))^[i] ts))).foldl max 0

def afterPrefix (ts : Board) : List Nat :=
  match start ts with
  | none => []
  | some p =>
    bits ts :: bits p.1 ::
      (List.range (p.2.length+1)).map (fun i => bits ((advance (price p))^[i] p.2))

/-- info: ((2073, some (2666, 3107)), 1850, some (2139, 2332)) -/
#guard_msgs in
#eval (describe full,describe missing)

/-- info: (3171, 2332) -/
#guard_msgs in
#eval (greedyPeak full,greedyPeak missing)

/-- info: ([2073, 2666, 3107, 2324, 1565, 798, 79, 79], [1850, 2139, 2332, 1661, 718, 319, 319]) -/
#guard_msgs in
#eval (afterPrefix full,afterPrefix missing)

/-- info: true -/
#guard_msgs in
#eval Join.finish full == none && Join.finish missing == none &&
  solveWithin 3106 full == none && solveWithin 3107 full == some false &&
  solveWithin 2331 missing == none && solveWithin 2332 missing == some true

/-- info: true -/
#guard_msgs in
#eval raw NAE.fano == some false && raw (NAE.fano.drop 2) == some true

theorem checked_threshold {ts : Board} {p : Prefix} {answer : Bool}
    (initial : Join.finish ts = none) (found : start ts = some p)
    (withPeak : solveWithin (price p) ts = some answer) :
    (∃ out,LegalRun (price p) ts out ∧ Join.finish out = some answer) ∧
    ∀ cap < price p, ∀ out,LegalRun cap ts out → Join.finish out = none := by
  refine ⟨solve_within_peak withPeak,?_⟩
  intro cap small out path
  cases h : Join.finish out with
  | none => rfl
  | some b =>
    obtain ⟨q,picked,lower⟩ := prefix_lower_bound initial path h
    have exact : p = q := Option.some.inj (found.symm.trans picked)
    exact ((Nat.not_le_of_gt small) (exact ▸ lower)).elim

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Controls
