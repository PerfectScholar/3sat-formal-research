import ResidualAffineDenialOrbitControls
import ResidualAffineCoverSlackPaddingControls
import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryDenialOrbit
import ResidualAffinePrivateDenialControls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin
open AffineDenialOrbit.Controls (counts test blocked)
open AffineCoverSlackHull.Closure.Padding (padded query)
open AffineCoverSlackHull.Closure.Padding.Controls (positive negative)

/-- info: ((14, 24, 0, 0), some true) -/
#guard_msgs in
#eval (counts (query (padded 5 (positive 8))), AffineDenialOrbit.run (query (padded 5 (positive 8))))

/-- info: ((15, 23, 1, 1), some false) -/
#guard_msgs in
#eval (counts (query (padded 5 (negative 8))), AffineDenialOrbit.run (query (padded 5 (negative 8))))

#guard AffineDenialOrbit.run (query (padded 5 (positive 8))) == some true
#guard AffineDenialOrbit.run (query (padded 5 (negative 8))) == some false

private def cycle : CNF Nat :=
  (List.range 12).map fun i => [(i,true),((i+1)%12,true),((i+2)%12,true)]

/-- info: ((12, 36, 12, 36), [1, 4096], none) -/
#guard_msgs in
#eval let q := query cycle
      let r := AffineDenialOrbit.reduced q
      (counts q,AffineCoverPhaseBudget.counts (AffineCoverPhaseBudget.packets r),AffineDenialOrbit.run q)

theorem orbitCycleSatisfiable : cycle.Satisfiable := by
  refine ⟨fun _ => true,?_⟩
  simp [cycle,CNF.eval_eq_true_iff,Clause.eval_cons]

open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryDenialOrbit (run)
open CanonicalResidual.AffinePrivateDenialPair.Controls (raw)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity.Controls (completeFive)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (run 0 raw,run 0 completeFive)
