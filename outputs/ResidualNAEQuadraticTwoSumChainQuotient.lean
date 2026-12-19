import ResidualNAEQuadraticTwoSumChainEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

open Iteration (Feasible)

def recognizePath (l : Layout) (ps : List Key) (e : Energy) : Option Energy :=
  let c := Budget.normalize e
  if decidePath c.2 l ps (-1) == some false then validateWith (fun _ _ => true) c ps else none

theorem recognize_path_exact {l : Layout} {ps : List Key} {e q : Energy}
    (h : recognizePath l ps e = some q) : Feasible q ↔ Feasible e := by
  let c := Budget.normalize e
  let check (es : List Coupling) (ps : List Key) : Bool := decidePath es l ps (-1) == some false
  have asCheck : recognizePath l ps e = validateWith check c ps := by
    dsimp only [recognizePath]
    change (if check c.2 ps then validateWith (fun _ _ => true) c ps else none) = _
    by_cases valid : check c.2 ps = true <;> simp [validateWith,valid]
  rw [asCheck] at h
  have exact := validate_with_exact (check := check) (ps := ps) (e := c) (q := q)
    (fun nd safe a => by
      have no := (decide_path_exact nd (beq_iff_eq.mp safe)).mpr
      by_contra bad
      exact Bool.false_ne_true (no ⟨a,by omega⟩))
    (Fixed.normalize_canonical e) h
  exact exact.trans (Budget.normalize_feasible e)

#print axioms recognize_path_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain
