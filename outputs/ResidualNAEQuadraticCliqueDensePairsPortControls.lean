import ResidualNAEQuadraticCliqueDensePairsPortProfiles

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.Controls

open Iteration (Feasible)

private def triangle (target : Int) : Energy :=
  (target,[((1,2),3),((1,3),-2),((2,3),1)])

private def paidRetraction (e : Energy) : Energy :=
  let enlarged := pad e
  Budget.contract enlarged (Budget.pins enlarged)

private def decode (k : Key) : Key := (k.1/2-16,k.2/2-16)

private def checkRetraction (e : Energy) : Bool :=
  let reduced := paidRetraction e
  let decoded := reduced.2.map (fun r => (decode r.1,r.2))
  let normalized := Budget.normalize e
  (reduced.1 == normalized.1) && ParityQuotient.fits normalized.2 decoded

theorem paid_retraction_exact (e : Energy) : Feasible (paidRetraction e) ↔ Feasible e :=
  (Budget.contract_exact (pad e)).trans (pad_exact e)

#guard (Budget.pins (pad (triangle (-6)))).length == 19
#guard (Budget.pins (pad (triangle (-7)))).length == 19
#guard (paidRetraction (triangle (-6))).2.length == 3
#guard (paidRetraction (triangle (-7))).2.length == 3
#guard checkRetraction (triangle (-6))
#guard checkRetraction (triangle (-7))

#eval ((Budget.pins (pad (triangle (-6)))).length,
  (paidRetraction (triangle (-6))).2.length,checkRetraction (triangle (-6)),checkRetraction (triangle (-7)))

#print axioms paid_retraction_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.Controls
