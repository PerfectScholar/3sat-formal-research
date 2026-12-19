import ResidualAffineCoverTwoCutsLearning
import ResidualAffineCoverTwoCutsBarrier

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverGuard.Restriction (rank)
open AffineRelativeBasis (select_length)

private abbrev familyEncode :=
  CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

theorem linear_encoding_learns_nothing {f : CNF Nat} (linear : HornPair.LinearThree f) :
    learn ([],familyEncode f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d used
  obtain ⟨e,_,r,_,certificate,_⟩ := learned_exact.mp used
  have small : rank [] [r,e] ≤ 2 := select_length [] [r,e]
  have live : XORSAT.Satisfiable [r,e] := certificate.1
  exact linear_live_rank_two_cell_cannot_refute linear small live certificate.2.2

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning

