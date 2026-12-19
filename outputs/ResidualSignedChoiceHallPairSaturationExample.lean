import ResidualSignedChoiceHallPairSaturationScan

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation

def acceptsPair : SignQuery := ([0,1,2,3],[0,1,2,3],[([0,1],[0,2]),([0,3],[1,3])])

def rejectsPair : SignQuery := ([0,1,2,3],[0,1,2,3],[([0,1],[0,2]),([0,3],[0,3])])

def beyondSaturation : SignQuery := ([0,1,2],[0,1,2],[([0,1],[0,2]),([0,2],[1,2])])

theorem saturation_accepts : solve acceptsPair = some true := by decide +kernel

theorem saturation_rejects : solve rejectsPair = some false := by decide +kernel

theorem one_pending_declines_both : signedMatch acceptsPair = none ∧ signedMatch rejectsPair = none := by decide +kernel

theorem saturation_declines_extra_cover : solve beyondSaturation = none := by decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation
