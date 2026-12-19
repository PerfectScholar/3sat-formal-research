import ResidualAffineCoverTwoCutsSharing
import ResidualAffineCoverGuardRestrictionControls

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverGuard.Restriction (rank encoded_rank_two_guard_open)
open AffineRelativeBasis (select_length)

set_option maxRecDepth 13000
set_option maxHeartbeats 2200000

private abbrev familyEncode :=
  CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

theorem linear_live_rank_two_cell_cannot_refute {f : CNF Nat} (linear : HornPair.LinearThree f)
    {h : Equations} (small : rank [] h ≤ 2) (live : XORSAT.Satisfiable h) :
    ask (h,familyEncode f) ≠ some false := by
  have prior := encoded_rank_two_guard_open linear small live
  change (!XORSAT.solve (AffineCoverClosure.close (h ++ [],familyEncode f)).1) = false at prior
  rw [List.append_nil] at prior
  have consistent : XORSAT.solve (AffineCoverClosure.close (h,familyEncode f)).1 = true := by
    cases hit : XORSAT.solve (AffineCoverClosure.close (h,familyEncode f)).1 <;> simp_all
  intro hit
  unfold ask AffineCoverPairClosure.finish at hit
  split at hit
  · simp [consistent] at hit
  · contradiction

theorem scan_linear_no_refutation {f : CNF Nat} (linear : HornPair.LinearThree f) :
    scan ([],familyEncode f) ≠ some false := by
  intro hit
  let q := (([] : Equations),familyEncode f)
  obtain ⟨e,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨r,_,last⟩ := List.exists_of_findSome?_eq_some found
  have out : probe q e r = some false := last
  by_cases viable : independent (stage q e) r = true
  · rw [probe_unshared q e r viable] at out
    have first := (join_false ..).mp ((join_false ..).mp out).1
    have on := (independent_exact q e r).mp viable
    have live : XORSAT.Satisfiable [r,e] := on.1
    have small : rank [] [r,e] ≤ 2 := select_length [] [r,e]
    exact linear_live_rank_two_cell_cannot_refute linear small live first.1
  · simp [probe,after,viable] at out

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

