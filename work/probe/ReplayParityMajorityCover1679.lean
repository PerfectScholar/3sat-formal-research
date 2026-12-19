import ResidualParityMajorityCoverPairs
import ResidualParityMajorityCoverReadout
import ReplayAffineSharedSplitObstruction1678

namespace CanonicalResidual.ParityMajorityCover.Replay

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (MajorityClosed)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout.AffineSplit (freeSupport)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout.AffineSplit.Replay (five coordinate probes five_live five_coordinate_support)

theorem five_needs_four_parts (m : Nat) (branches : Fin m → (Nat → Bool) → Prop)
    (sound : ∀ i a, branches i a → five.Holds a)
    (cover : ∀ a, five.Holds a → ∃ i, branches i a)
    (closed : ∀ i, MajorityClosed (branches i)) : 4 ≤ m := by
  have inside : coordinate ∈ probes.2 := by simp [probes]
  have count := Readout.readout_cover_lower (v := 0) inside five_live branches sound cover closed
  change 2 ^ ((freeSupport probes coordinate).length / 2) ≤ Fintype.card (Fin m) at count
  rw [five_coordinate_support,Fintype.card_fin] at count
  exact count

theorem five_paired_cover :
    ∃ fs : Word (Fin 2) → CNF (Fin 5),
      (∀ i r, r ∈ fs i → r.length ≤ 2) ∧
      ∀ a, tally a = 0 ↔ ∃ i, (fs i).eval a = true :=
  parity_paired_cover 4 0

private def sampleWord (code : Nat) : Word (Fin 5) := fun i => code.testBit i.val

private def samplePhase (a : Word (Fin 5)) : Nat :=
  (a 0 + a 1).toNat + 2*(a 2 + a 3).toNat

private def sampleEven (a : Word (Fin 5)) : Bool :=
  !(a 0 + a 1 + a 2 + a 3 + a 4)

private def sampleCounts : List Nat := (List.range 4).map fun tag =>
  ((List.range 32).map sampleWord).countP (fun a => sampleEven a && samplePhase a == tag)

#eval sampleCounts
#guard sampleCounts == [4,4,4,4]

end CanonicalResidual.ParityMajorityCover.Replay
