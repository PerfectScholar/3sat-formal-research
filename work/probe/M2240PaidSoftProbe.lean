import M2240SoftProbe

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftProbe

def tracePaid (e : Energy) :=
  let r := PaidCore.record (ParityCore.initial e.2)
  let gap := ParityCore.remainingSlack e r.1
  let base := ParityCore.pinsAt gap r.1.2
  let groups := (PaidCore.tight gap r.2).map Prod.snd
  let learn := (PaidCore.learn base groups).map (base ++ ·)
  (e.1-Budget.floor e.2,r.1.1,gap,base.length,groups.length,learn.map List.length)

#eval tracePaid (soft (-1,[]))
#eval tracePaid (soft (trial (-6)))
#eval tracePaid (soft (trial (-7)))

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftProbe
