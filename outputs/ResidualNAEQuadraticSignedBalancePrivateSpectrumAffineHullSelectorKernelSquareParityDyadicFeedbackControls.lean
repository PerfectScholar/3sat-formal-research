import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicFeedbackClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

def dead : System := [[(0,3),(1,4),(2,4),(3,4),(4,-5)]]
def live : System := [[(0,3),(1,3),(2,-2),(3,2),(4,2)]]

theorem previous_dead_fixed : Saturation.step dead (Precision.initial dead)=some (Precision.initial dead) := by decide +kernel

theorem previous_dead_close : Precision.close dead=some (Precision.initial dead) :=
  Saturation.fixed_iterate dead _ _ previous_dead_fixed

theorem product_dead_rejects : runSystem 0 dead=some false := by decide +kernel

theorem dead_unsat : ¬∃ a,Satisfies dead a :=
  fun model=>Bool.false_ne_true ((run_exact 0 dead false product_dead_rejects).mpr model)

def newRelation : Eqn := ⟨[0,2,3,4],false⟩

theorem previous_live_fixed : Saturation.step live (Precision.initial live)=some (Precision.initial live) := by decide +kernel

theorem previous_lacks_relation :
    PhaseJoin.AffineWidthTwo.implies (Precision.initial live,newRelation)=false := by decide +kernel

theorem first_growth :
    (step live (Precision.initial live)).map List.length=some 2 := by decide +kernel

theorem new_entails_relation :
    PhaseJoin.AffineWidthTwo.implies ((step live (Precision.initial live)).getD [],newRelation)=true := by decide +kernel

theorem duplicate_pullbacks :
    (Saturation.normalize [0,1,2,3,4] (pulledRows (Saturation.quotient live (Precision.initial live)))).map
      (fun e=>(e.vars,e.rhs))=
        [([0,1],false),([1,2,3,4],false),([],false),([1,2,3,4],false)] := by decide +kernel

theorem live_sat : ∃ a,Satisfies live a := by
  refine ⟨fun x=>x≤2,?_⟩
  intro v vm
  simp [live] at vm
  subst v
  decide

#print axioms previous_dead_fixed
#print axioms previous_dead_close
#print axioms product_dead_rejects
#print axioms dead_unsat
#print axioms previous_live_fixed
#print axioms previous_lacks_relation
#print axioms first_growth
#print axioms new_entails_relation
#print axioms duplicate_pullbacks
#print axioms live_sat

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback.Controls


