import ResidualProbeSharedSeedPairCoverRookRecover
import ResidualProbeSharedSeedPairCoverRookCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery.Examples

open TwinQuotient (WeightedQuery weightedWithin)

private def path : Edges := [(10,11),(12,10),(12,13),(14,13)]
private def weights : Edges := [(10,10),(11,9),(12,9),(13,1),(14,5)]
private def query (budget : Nat) : WeightedQuery := ((path,weights),budget)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

theorem path_returns (budget : Nat) : (solve (query budget)).isSome = true := by
  have checked : ((recover path).map (fun cs => RookLayout.check path (RookLayout.dense cs))).getD false = true := by
    decide +kernel
  cases result : recover path with
  | none => simp [result] at checked
  | some cs =>
    simp only [result,Option.map_some,Option.getD_some] at checked
    change ((recover path).bind (RookLayout.solve (query budget))).isSome = true
    rw [result]
    simp only [Option.bind_some,RookLayout.solve,RookLayout.decideDense]
    change (if RookLayout.check path (RookLayout.dense cs) then some _ else none).isSome = true
    simp only [checked,ite_true,Option.isSome_some]

theorem path_accepts : solve (query 11) = some true := by
  have yes : weightedWithin (query 11) := (RookLayout.solve_exact RookLayout.Examples.solve_accepts).mp rfl
  have available := path_returns 11
  cases answer : solve (query 11) with
  | none => simp [answer] at available
  | some b => simp [(solve_exact answer).mpr yes]

theorem path_rejects : solve (query 10) = some false := by
  have no : ¬ weightedWithin (query 10) := fun yes =>
    Bool.false_ne_true ((RookLayout.solve_exact RookLayout.Examples.solve_rejects).mpr yes)
  have available := path_returns 10
  cases answer : solve (query 10) with
  | none => simp [answer] at available
  | some b => exact congrArg some (Bool.eq_false_iff.mpr (fun yes => no ((solve_exact answer).mp yes)))

private def claw : Edges := [(1,2),(1,3),(1,4)]
private def pentagon : Edges := [(1,2),(2,3),(3,4),(4,5),(5,1)]

theorem claw_has_three_stars : (incident (stars claw) 1).length = 3 := by decide +kernel

theorem claw_candidate_is_rejected : (recover claw).isSome = true ∧ solve ((claw,[]),0) = none := by
  constructor <;> decide +kernel

theorem pentagon_has_two_stars : (vertices pentagon).all (fun v => (incident (stars pentagon) v).length == 2) = true := by
  decide +kernel

theorem pentagon_fails_coloring : recover pentagon = none := by decide +kernel

#eval (solve (query 11),solve (query 10),solve ((claw,[]),0),solve ((pentagon,[]),0))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery.Examples
