import ResidualHornCliqueRowsNative
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Complexity.FineGrained.CliqueGrouping

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.CliqueRows

open Cslib.Complexity
open Turing.MultiTapeTM

theorem w1_hard : WHard 1 encoding projectedRows Language :=
  Clique_wHard.trans reduction

theorem not_fpt_under_eth (h : ETH) : Language ∉ FPT encoding projectedRows :=
  fun solve => h.clique_not_mem_FPT (reduction.mem_FPT solve)

/-- The lower bound also holds for a solver that only has to be correct under
the promise that the ordinary clauses are negative and binary. -/
theorem no_promised_fpt_under_eth (h : ETH) :
    ¬ ∃ solve : Mixed → Bool, ComputableInFPTTime solve encoding encBool projectedRows ∧
      ∀ p, NegativeBinary p.2 → (solve p = true ↔ ∃ a, MixedHolds p a) := by
  rintro ⟨solve,fast,exact⟩
  apply h.clique_not_mem_FPT
  refine mem_FPT_iff_computableInFPTTime.mpr ⟨solve ∘ encode,
    fast.comp (encode_poly.computableInFPTTime CliqueInstance.m) (h := id) prepared_parameter,?_⟩
  intro q
  have shape := conflicts_negative q
  have reduced : q ∈ Clique ↔ ∃ a,MixedHolds (encode q) a :=
    (encode_exact q).trans (and_iff_right shape)
  exact reduced.trans (exact (encode q) shape).symm

private def haveEdge : CliqueInstance := ⟨⟨[5,9,5],[(9,5)]⟩,2⟩
private def noEdge : CliqueInstance := ⟨⟨[5,9,5],[]⟩,2⟩
private def oversized : CliqueInstance := ⟨⟨[5,9,5],[(9,5)]⟩,1000000⟩

theorem clique_controls :
    projectedRows (encode haveEdge) = 2 ∧ projectedRows (encode noEdge) = 2 ∧
    runMixed 2 (encode haveEdge) = some true ∧ runMixed 2 (encode noEdge) = some false ∧
    (board oversized).length = 4 := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.CliqueRows
