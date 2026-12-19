import ResidualColourCrownLift

namespace CanonicalResidual.ColourApexFold.CrownLift

open OpenTwinQuotient
open TerminalPadding.PairBank.Choice

theorem twin_quotient_identity {g : Graph} (hScope : PairQuotient.ScopedEdges g)
    (distinct : DistinctNeighbourhoods g) (uniqueV : g.1.Nodup) (uniqueE : g.2.Nodup) :
    collapse g = g := by
  have fixed {v : Nat} (live : v ∈ g.1) : representative g v = v :=
    distinct _ (representative_spec live).1 _ live (representative_spec live).2
  have emitFixed {v : Nat} (live : v ∈ g.1) : SignedTwin.lookup (representatives g) v = v := by
    exact (TileKeys.lookup_map v _ live).trans (fixed live)
  apply Prod.ext
  · change (g.1.filter (SignedTwin.stableName (representatives g))).dedup = g.1
    have all : g.1.filter (SignedTwin.stableName (representatives g)) = g.1 := by
      apply List.filter_eq_self.mpr
      intro v hv
      simp [SignedTwin.stableName,emitFixed hv]
    rw [all]
    exact uniqueV.dedup
  · rw [collapsed_edges hScope]
    have all : g.2.map (fun e => (representative g e.1,representative g e.2)) = g.2.map id := by
      apply List.map_congr_left
      intro e he
      exact Prod.ext (fixed (hScope e he).1) (fixed (hScope e he).2)
    rw [all,List.map_id]
    exact uniqueE.dedup

theorem lift_twin_quotient_fixed {g : Graph} (hScope : PairQuotient.ScopedEdges g)
    (distinct : DistinctNeighbourhoods g) (incident : WithoutIsolates g) {t : Nat} (many : 2 < t) :
    collapse (lift t g) = lift t g :=
  twin_quotient_identity (lift_scoped hScope t) (lift_distinct_neighbourhoods distinct incident many)
    (List.nodup_dedup _) (List.nodup_dedup _)

end CanonicalResidual.ColourApexFold.CrownLift
