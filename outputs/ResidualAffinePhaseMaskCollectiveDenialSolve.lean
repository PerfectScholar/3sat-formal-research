import ResidualAffinePhaseMaskCollectiveDenialSweep

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)

def prepare (q : Query) : Query :=
  contract (Feedback.close (DenialAntichain.prepare (contract q)))

theorem prepare_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (prepare q) a ↔ AffineUnitPropagation.Holds q a :=
  (contract_exact _ a).trans ((Feedback.close_exact _ a).trans
    ((DenialAntichain.prepare_exact _ a).trans (contract_exact q a)))

def solve (q : Query) : Option Bool :=
  (DenialAntichain.attempt (prepare q)).orElse (fun _ => DenialAntichain.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases direct : DenialAntichain.attempt (prepare q) with
  | none => exact DenialAntichain.solve_exact (by simpa [solve,direct] using hit)
  | some answer =>
    have same : answer = b := by simpa [solve,direct] using hit
    subst b
    exact (DenialAntichain.attempt_exact direct).trans (exists_congr (prepare_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : DenialAntichain.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases direct : DenialAntichain.attempt (prepare q) <;> simp [direct,prior] at found
  | some a =>
    have same : a = true ↔ b = true := (solve_exact found).trans (DenialAntichain.solve_exact prior).symm
    cases a <;> cases b <;> simp_all

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i checked
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp checked)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial
