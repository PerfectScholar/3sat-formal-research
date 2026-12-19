import ResidualNAEQuadraticSignedBalancePrimitiveModFour
import ResidualNAEQuadraticSignedBalanceGramControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrimitiveModFour.Controls

open Gram.Controls (doubledState)
open ModFourFeedback.Controls (six witness)
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

theorem regained_rejection :
    ModFour.consistent doubledState=true ∧ consistent doubledState=false :=
  ⟨Gram.Controls.modular_live,by decide +kernel⟩

theorem six_live : consistent six=true :=
  consistent_of_model six witness ModFourFeedback.Controls.witness_six

def oddPrimitive : Feedback.State := ([],[[(8,true),(8,true),(9,true),(9,true),(10,true),(10,true)]])

theorem odd_primitive_rejection : consistent oddPrimitive=false := by decide +kernel

#print axioms regained_rejection
#print axioms six_live
#print axioms odd_primitive_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrimitiveModFour.Controls
