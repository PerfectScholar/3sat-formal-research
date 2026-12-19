import ResidualAffineObservationConditionedNative

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ConditionedComponents.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineClauseVolume (Query)
open AffineObservationRank (coordinates)
open AffineObservationRank.Conditioned (cutBasis condition inspect cutBasis_minimal cutBasis_determines)
open ClosedComponentSqueeze (assignments assignments_count)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 8500000
set_option maxRecDepth 20000

private def bridge : Query := ([],[[(0,true),(1,true)],[(2,true),(3,true)],[(0,false),(2,false)]])

theorem bridge_controls :
    (coordinates bridge).length = 4 ∧
    AffineObservationRank.Components.solve 2 bridge = none ∧
    AffineObservationRank.solve 2 (condition bridge [0] [false]) = none ∧
    AffineObservationRank.Components.solve 2 (condition bridge [0] [false]) = some true ∧
    inspect 1 2 bridge [0] = some true ∧
    AffineObservationRank.Conditioned.solve 1 2 bridge = some true := by
  decide +kernel

private def aliasNames (n : Nat) : List Nat := List.range (n+1)

private def aliasBoard (n : Nat) : AffineRows.Equations :=
  (aliasNames n).map fun v => ⟨[0,v],false⟩

private theorem alias_exact (n : Nat) (a : Nat → Bool) :
    (aliasBoard n).Holds a ↔ ∀ v ∈ aliasNames n,a v = a 0 := by
  simp only [aliasBoard,AffineSystem.Holds,List.forall_mem_map]
  apply forall₂_congr
  intro v _
  change a 0 + (a v + 0) = false ↔ a v = a 0
  cases a 0 <;> cases a v <;> decide

theorem alias_cut_rank_one (n : Nat) : (cutBasis (aliasBoard n) (aliasNames n)).length = 1 := by
  have base : (aliasBoard n).Holds (fun _ => false) := (alias_exact ..).mpr fun _ _ => rfl
  have ones : (aliasBoard n).Holds (fun _ => true) := (alias_exact ..).mpr fun _ _ => rfl
  have first : 0 ∈ aliasNames n := by simp [aliasNames]
  have upper := cutBasis_minimal ⟨_,base⟩ (aliasNames n) [0] (by
    intro a b ha hb agrees v hv
    exact ((alias_exact n a).mp ha v hv).trans ((agrees 0 (by simp)).trans
      (((alias_exact n b).mp hb v hv).symm)))
  have nonzero : (cutBasis (aliasBoard n) (aliasNames n)).length ≠ 0 := by
    intro h
    have empty := List.length_eq_zero_iff.mp h
    have impossible := cutBasis_determines (cut := aliasNames n) base ones
      (fun _ hv => (List.not_mem_nil (empty ▸ hv)).elim) 0 first
    exact Bool.false_ne_true impossible
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at upper
  omega

theorem alias_cut_phases (n : Nat) :
    (assignments 1 (cutBasis (aliasBoard n) (aliasNames n))).length = 2 := by
  have fit : (cutBasis (aliasBoard n) (aliasNames n)).length ≤ 1 := (alias_cut_rank_one n).le
  simp only [assignments_count fit,alias_cut_rank_one,pow_one]

private def triple (a b c : Nat) : Clause Nat := [(a,true),(b,true),(c,true)]

private def bad : CNF Nat :=
  [triple 0 1 4,triple 0 3 6,triple 0 2 3,triple 4 5 6,triple 1 3 5,triple 1 2 6]

private def good : CNF Nat :=
  [triple 0 1 4,triple 0 3 6,triple 0 4 3,triple 4 5 6,triple 1 3 5,triple 1 2 6]

private def linked (p : CNF Nat) : CNF Nat :=
  p ++ [triple 17 18 20,triple 16 18 19,triple 18 19 20,triple 2 16 32]

private def mixedBoard (p : CNF Nat) : Query := ColumnQuotient.mixed (ColumnQuotient.quotient p)

theorem linked_controls :
    ObservationComponents.quick 2 (linked good) = none ∧
    ObservationComponents.quick 2 (linked bad) = none ∧
    inspect 1 2 (mixedBoard (linked good)) [2] = some true ∧
    inspect 1 2 (mixedBoard (linked bad)) [2] = some false ∧
    quick 1 2 (linked good) = some true ∧
    quick 1 2 (linked bad) = some false := by
  decide +kernel

private def packed (p : CNF Nat) : CNF Nat := (pad (LinearEncoding.reduce (toEUThreeSAT p))).dedup

theorem raw_routes :
    solveRecovered 1 2 (packed (linked good)) = some true ∧
    solveRecovered 1 2 (packed (linked bad)) = some false := by
  have yes : recoverPositive (packed (linked good)) = some (linked good) := recover_compiled (by decide +kernel)
  have no : recoverPositive (packed (linked bad)) = some (linked bad) := recover_compiled (by decide +kernel)
  exact ⟨by simp [solveRecovered,compactSolve,yes,linked_controls.2.2.2.2.1],
    by simp [solveRecovered,compactSolve,no,linked_controls.2.2.2.2.2]⟩

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ConditionedComponents.Replay
