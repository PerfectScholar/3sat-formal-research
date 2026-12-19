import ResidualProbeSharedSeedPairCoverRookDemandShared
import ResidualProbeSharedSeedPairCoverAdditiveCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandShared.Examples

open TwinQuotient (weightedWithin)
open RookCliqueCut (clique cuts outside)
open RookDemandQuotient (key)

private def base : Edges := [(1,2),(1,3),(2,3),(1,4),(2,4),(1,6),(2,7),(4,5)]
private def joined : Edges := base ++ [(6,7)]
private def triple : List Nat := RookRecovery.star base (1,3)
private def costs : Edges := [(1,5),(2,9),(3,2),(4,1),(5,4),(6,7),(7,1)]

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem different_histories :
    outside base triple (some 1) ≠ outside base triple (some 2) := by decide +kernel

theorem same_future :
    key (visible base triple) (outside base triple (some 1)) =
      key (visible base triple) (outside base triple (some 2)) := by decide +kernel

theorem one_price_per_key :
    (raw (base,costs) triple).length = 4 ∧ (offers (base,costs) triple).length = 2 ∧
      ([4],9) ∈ offers (base,costs) triple ∧ ([4],19) ∉ offers (base,costs) triple := by decide +kernel

theorem added_edge_separates :
    key (visible joined triple) (outside joined triple (some 1)) ≠
      key (visible joined triple) (outside joined triple (some 2)) ∧
      (offers (joined,costs) triple).length = 3 := by decide +kernel

theorem base_price : minimum (base,costs) = some 9 := by
  have listed : triple ∈ cuts base := by decide +kernel
  have ok : clique base triple = true := by decide +kernel
  have compiled : (RookNestedCut.compile (Pivot.drop base triple)).isSome = true := by decide +kernel
  have yes : CoverAdditive.whole 7 ((base,costs),9) = some true := by decide +kernel
  have no : CoverAdditive.whole 7 ((base,costs),8) = some false := by decide +kernel
  have yes' := (CoverAdditive.whole_exact yes).mp rfl
  have no' : ¬ weightedWithin ((base,costs),8) := fun h => Bool.false_ne_true ((CoverAdditive.whole_exact no).mpr h)
  rw [minimum_eq]
  cases result : RookNestedCut.minimum (base,costs) with
  | none =>
    have notReady := (RookNestedCut.minimum_none (base,costs)).mp result triple listed ok
    have missing := (RookNestedCut.compile_none (Pivot.drop base triple,costs)).mpr notReady
    simp [missing] at compiled
  | some n =>
    have upper := (RookNestedCut.minimum_exact result 9).mpr yes'
    have lower : ¬ n ≤ 8 := fun cheap => no' ((RookNestedCut.minimum_exact result 8).mp cheap)
    have equal : n = 9 := by omega
    exact congrArg some equal

theorem base_accepts : solve ((base,costs),9) = some true := by simp [solve,base_price]

theorem base_rejects : solve ((base,costs),8) = some false := by
  rw [solve,base_price]
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandShared.Examples
