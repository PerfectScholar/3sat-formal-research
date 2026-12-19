import ResidualOppositeBinarySeparatedQuietReplay

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open Feedback (Target catalogue catalogue_poly offer offer_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev Q := encQuery
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev T := encPair (encPair encNat encNat) encBool

theorem replayQuiet_poly : ComputableInPolyTime replayQuiet Q encBool := by
  let picks := catalogue_poly.comp (snd G C)
  let anyOffer := anyWithInput (test := fun q t => offer (q,t)) picks offer_poly
  let report := bool_and' exteriorOpen_poly (bool_not.comp anyOffer)
  apply report.of_enc_eq
  intro q
  simp only [replayQuiet,replayGate_exact,replayOffer_exact,Function.comp_apply,
    List.any_eq_not_all_not,Bool.not_not]

end CanonicalResidual.OppositeBinaryBalance.Separated
