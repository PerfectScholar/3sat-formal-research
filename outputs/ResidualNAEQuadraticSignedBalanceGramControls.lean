import ResidualNAEQuadraticSignedBalanceGramNative
import ResidualNAEQuadraticSignedBalanceModFourFeedbackControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Gram.Controls

open ModFour.Controls (complements)
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

/-- Duplicate every literal rather than the clause: a modular projection can
forget the original unscaled integer equality. -/
def doubledRows : Constraint.Balances := complements.map (fun r=>r++r)
def doubledState : Feedback.State := ([],doubledRows)

theorem modular_live : ModFour.consistent doubledState=true := by decide +kernel

theorem normalized_gram_shape :
    (compile doubledState).1= -112 ∧ (compile doubledState).2.Perm (CliqueBalance.uniform [1,2,3,4,5,6,7] 16) := by decide +kernel

theorem uniform_rejects : CliqueBalance.fast (compile doubledState)=some false := by decide +kernel

theorem doubled_impossible : ¬∃ a,Feedback.Models doubledState a := by
  have h := CliqueBalance.fast_exact uniform_rejects
  intro fit
  exact Bool.false_ne_true (h.mpr ((compile_exact doubledState).mpr fit))

theorem scaled_modular_loses_information :
    ModFour.consistent ModFour.Controls.abstractState=false ∧
      ModFour.consistent doubledState=true ∧ ¬∃ a,Feedback.Models doubledState a :=
  ⟨ModFour.Controls.modular_rejection,modular_live,doubled_impossible⟩

#print axioms modular_live
#print axioms normalized_gram_shape
#print axioms uniform_rejects
#print axioms doubled_impossible
#print axioms scaled_modular_loses_information

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Gram.Controls
