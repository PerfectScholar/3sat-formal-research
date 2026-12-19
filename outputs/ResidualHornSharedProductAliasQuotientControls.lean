import ResidualHornSharedProductAliasQuotientNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.AliasQuotient

open Cslib.Logic.PL Cslib.Complexity
open SharedJoinHardness (Frames)

set_option maxHeartbeats 8900000
set_option maxRecDepth 25000

private def complement : Frames := ([[(0,true),(1,false)]],[⟨[0,1],true⟩])

theorem fixed_support_can_still_merge : Frontier.step complement = complement ∧
    (coordinateNames (quotient complement)).length = 1 ∧ solve complement = some true := by decide +kernel

private def linked : Frames :=
  ([[(1,false),(2,true)],[(1,true),(2,false)],[(0,false),(2,false)]],[⟨[0,1],false⟩])

theorem transfer_exposes_cross_source_alias :
    sameClass linked.2 0 2 = false ∧ sameClass (transfer linked).2 0 2 = true ∧
      (coordinateNames (quotient linked)).length = 1 ∧
      (ProductClosure.pairs (coordinateNames linked)).length = 3 ∧
      (ProductClosure.pairs (coordinateNames (quotient linked))).length = 0 ∧ solve linked = some true := by decide +kernel

private def conflict : Frames :=
  ([[(0,false),(1,true)],[(0,true),(1,false)]],[⟨[0,1],true⟩])

theorem opposing_sources_refuted_before_lift :
    XORSAT.solve conflict.2 = true ∧ XORSAT.solve (transfer conflict).2 = false ∧
      quotient conflict = ([[]],[]) ∧ solve conflict = some false := by decide +kernel

private def threeWay : Frames := ([[(0,true),(1,true)],[(1,true),(2,true)]],[⟨[0,1,2],false⟩])

theorem ternary_interaction_remains : (coordinateNames (quotient threeWay)).length = 3 ∧
    (quotient threeWay).2.any (fun e => e.vars.length == 3) = true := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.AliasQuotient
