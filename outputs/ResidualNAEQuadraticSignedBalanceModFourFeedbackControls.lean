import ResidualNAEQuadraticSignedBalanceModFourFeedback
import ResidualNAEQuadraticSignedBalanceModFourControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFourFeedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open ModFour.Controls (complements abstractState)
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def six : Feedback.State := ([],complements.drop 1)
def names7 : List Nat := [1,2,3,4,5,6,7]

theorem six_relaxations_live :
    XORSAT.solve (AffineProjection.system six)=true ∧ ModFour.consistent six=true := by decide +kernel

theorem stronger_equalities :
    AffineProjection.forces (AffineProjection.system six) ((1,2),false)=false ∧
    ModFourInference.forces six ((1,2),false)=true ∧
    AffineProjection.forces (AffineProjection.system six) ((1,4),true)=false ∧
    ModFourInference.forces six ((1,4),true)=true := by decide +kernel

def witness (v : Nat) : Bool := [1,2,3].contains v

theorem witness_six : Feedback.Models six witness := by
  constructor
  · simp [six,CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.pins_hold]
  · intro r rm
    simp [six,complements,ModFour.Controls.lits] at rm
    rcases rm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem six_preserved : Feedback.OptionModels (close six) witness :=
  (close_exact six witness).mpr witness_six

theorem seven_rejected : close abstractState=none := by
  have stopped : GenericFeedback.tick propose (Feedback.scopeNames abstractState) (some abstractState)=none := by
    simp [GenericFeedback.tick,GenericFeedback.improve,propose,ModFourInference.propagateWith,
      ModFour.Controls.modular_rejection]
  rw [close,GenericFeedback.fast_close_eq,GenericFeedback.close,Function.iterate_succ_apply,stopped]
  exact Function.iterate_fixed (show GenericFeedback.tick propose (Feedback.scopeNames abstractState) none=none from rfl) _

#print axioms six_relaxations_live
#print axioms stronger_equalities
#print axioms witness_six
#print axioms six_preserved
#print axioms seven_rejected

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFourFeedback.Controls

