import ResidualAffineObservationRankNative
import ReplayExactOneColumn1778
import ResidualAffinePhaseMaskSeedBinary

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ObservationRank.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineClauseVolume (Query)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open ColumnQuotient (quotient mixed denyAll)

set_option maxHeartbeats 4300000
set_option maxRecDepth 16000

private def triple (a b c : Nat) : Clause Nat := [(a,true),(b,true),(c,true)]

private def sixRows : CNF Nat :=
  [triple 0 1 4,triple 0 3 6,triple 0 2 3,triple 4 5 6,triple 1 3 5,triple 1 2 6]

private def sixQuery : Query := mixed (quotient sixRows)

private def threeDenials : CNF Nat :=
  [denyAll (triple 0 1 4),denyAll (triple 1 3 5),denyAll (triple 1 2 6)]

theorem exactly_three_incompatible :
    (∀ c ∈ sixQuery.2, ∀ d ∈ sixQuery.2,
      ∃ a : Nat → Bool, sixQuery.1.Holds a ∧ c.eval a = true ∧ d.eval a = true) ∧
    threeDenials.length = 3 ∧ threeDenials ⊆ sixQuery.2 ∧
    ¬ AffineClauseVolume.Satisfiable (sixQuery.1,threeDenials) := by
  refine ⟨ColumnQuotient.Replay.pair_compatibility_incomplete.1,rfl,?_,?_⟩
  · have subset : threeDenials.all sixQuery.2.contains = true := by decide +kernel
    intro r hr
    exact List.contains_iff_mem.mp (List.all_eq_true.mp subset r hr)
  · have result : AffineObservationRank.solve 2 (sixQuery.1,threeDenials) = some false := by decide +kernel
    exact fun model => Bool.false_ne_true ((AffineObservationRank.solve_exact result).mpr model)

theorem six_row_controls :
    (AffineObservationRank.coordinates sixQuery).length = 2 ∧
    AffineObservationRank.solve 1 sixQuery = none ∧ quick 2 sixRows = some false := by
  decide +kernel

private def denseBase : AffineRows.Equations := [⟨[0,2,3,4],false⟩]

private def denseBad : Query :=
  (denseBase,[[(0,false),(1,false)],[(0,false),(1,true)],[(0,true),(1,false)],[(0,true),(1,true)]])

private def denseGood : Query :=
  (denseBase,[[(0,false),(1,false)],[(0,false),(1,true)],[(0,true),(1,false)],[(0,true),(1,false)]])

theorem dense_readout_controls :
    (XORSAT.labels (SeedBinary.extend denseBad)).length = 5 ∧
    (AffineObservationRank.coordinates denseBad).length = 2 ∧
    (AffineObservationRank.coordinates denseGood).length = 2 ∧
    SeedBinary.compile denseBad = none ∧ SeedBinary.compile denseGood = none ∧
    AffineObservationRank.solve 2 denseBad = some false ∧
    AffineObservationRank.solve 2 denseGood = some true := by
  decide +kernel

private def packed (p : CNF Nat) : CNF Nat := (pad (LinearEncoding.reduce (toEUThreeSAT p))).dedup

theorem raw_route : solveRecovered 2 (packed sixRows) = some false := by
  have first : recoverPositive (packed sixRows) = some sixRows := recover_compiled (by decide +kernel)
  simp [solveRecovered,first,compactSolve,six_row_controls.2.2]

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ObservationRank.Replay
