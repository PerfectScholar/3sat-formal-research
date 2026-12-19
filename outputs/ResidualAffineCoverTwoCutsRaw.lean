import ResidualAffineCoverTwoCuts

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support_mem)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (shift shift_good encode_sat)

set_option maxRecDepth 13200
set_option maxHeartbeats 2400000

def runCNF (f : CNF Nat) : Answer :=
  if EUThreeSAT.syntaxCheck f then
    run (AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift f))
  else none

theorem runCNF_exact {f : CNF Nat} {bit : Bool} (hit : runCNF f = some bit) :
    bit = true ↔ f.Satisfiable := by
  unfold runCNF at hit
  split at hit
  · rename_i checked
    have shape := (EUThreeSAT.syntaxCheck_iff _).mp checked
    have good := shift_good shape
    have nz : AffineCoverGuard.Linear.Nonzero (shift f) := by
      intro c hc zero
      obtain ⟨lit,used,eq⟩ := support_mem.mp zero
      have marked := List.all_eq_true.mp (good.2 c hc) lit used
      simp [eq] at marked
    have faithful := exists_congr (AffineCoverGuard.Restriction.ScopePair.Shared.compile_exact good.1 nz)
    have orig : AffineCoverLeaf.SAT (AffineCoverGuard.Linear.query (shift f)) ↔ f.Satisfiable := by
      rw [← encode_sat shape]
      simp [AffineCoverGuard.Linear.query,AffineCoverLeaf.SAT,AffineSystem.Holds,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode]
    exact (run_correct _ _ hit).trans (faithful.trans orig)
  · contradiction

theorem runCNF_keeps_prior {f : CNF Nat} {bit : Bool}
    (prior : AffineCoverGrouped.Saturation.runCNF f = some bit) : runCNF f = some bit := by
  unfold AffineCoverGrouped.Saturation.runCNF at prior
  split at prior
  · rename_i well
    simpa [runCNF,well] using run_keeps_prior prior
  · contradiction

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

