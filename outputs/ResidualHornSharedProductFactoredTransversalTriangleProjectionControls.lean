import ResidualHornSharedProductFactoredTransversalTriangleProjectionReplay
import ResidualHornSharedProductFactoredTransversalTriangleProjectionWidth

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)

set_option maxRecDepth 19000
set_option maxHeartbeats 3300000

private def sevenRows : CNF Nat :=
  [[(0,true),(1,true),(2,true)],
   [(0,false),(3,true),(4,true)],[(0,false),(5,true),(6,true)],
   [(1,false),(7,true),(8,true)],[(1,false),(9,true),(10,true)],
   [(2,false),(11,true),(12,true)],[(2,false),(13,true),(14,true)]]

theorem six_blocker_names_eight_clauses :
    sourceBuckets sevenRows 1 = ([6,9],[12,15],[18,21]) ∧
    (expanded (sourceBuckets sevenRows 1)).length = 8 := by
  have concrete : sourceBuckets sevenRows 1 = ([6,9],[12,15],[18,21]) := rfl
  exact ⟨concrete,by rw [expanded_count,concrete]; rfl⟩

theorem eight_clauses_necessary {f : CNF Nat}
    (correct : ∀ a : Assignment,f.eval a = true ↔ Allows (sourceBuckets sevenRows 1) a) :
    8 ≤ f.length := by
  let b : Buckets := ([6,9],[12,15],[18,21])
  have concrete : sourceBuckets sevenRows 1 = b := six_blocker_names_eight_clauses.1
  rw [concrete] at correct
  have disjoint : DisjointBuckets b := by simp [DisjointBuckets,b,List.disjoint_left]
  have distinct : b.1.Nodup ∧ b.2.1.Nodup ∧ b.2.2.Nodup := by decide
  exact equivalent_cnf_length_lower_bound disjoint distinct correct

private def livePins : List (Literal Nat) :=
  [(1,true),(6,true),(10,true),(12,true),(16,true),(19,true),(22,true)]

private def blockedPins : List (Literal Nat) :=
  [(1,true),(6,true),(10,true),(12,true),(16,true),(18,true),(22,true)]

theorem replay_selects_clear_slot :
    replay 1 (sourceBuckets sevenRows 1) livePins =
      some ([(3,false),(4,false),(5,true)] ++ livePins) ∧
    replay 1 (sourceBuckets sevenRows 1) blockedPins = none := ⟨rfl,rfl⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection
