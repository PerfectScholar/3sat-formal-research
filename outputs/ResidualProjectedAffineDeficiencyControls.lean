import ResidualProjectedAffineDeficiencyNative
import ResidualCNFPinHall
import ResidualProjectedScopeAffineFeedbackControls

namespace CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency.Controls

open Cslib.Logic.PL
open CanonicalResidual.CNFPinHall.CofactorKeys
open ScopePeel.AffineFeedback.Controls (parityRows parityRows_exact)

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

def seed : CNF Nat := parityRows 0 1 2 false

def loose : CNF Nat :=
  [[(0,true),(3,true),(4,true)],[(0,true),(5,true),(6,true)],
   [(3,true),(5,true),(7,true)],[(4,true),(6,true),(7,true)]]

def balanced : CNF Nat := [[(8,true),(9,true)],[(8,false),(9,false)]]

def withLoose : CNF Nat := seed ++ loose

def withBalanced : CNF Nat := withLoose ++ balanced

theorem affine_contrast : Implies withBalanced ⟨[8,9],true⟩ ∧ ¬ Implies seed ⟨[8,9],true⟩ := by
  constructor
  · intro a model
    have pair := (Bool.and_eq_true_iff.mp (CNF.eval_append a withLoose balanced ▸ model)).2
    cases h0 : a 8 <;> cases h1 : a 9 <;>
      simp_all [balanced,CNF.eval_cons,Clause.eval_cons,Literal.eval,AffineEquation.Holds,
        Bool.add_eq_xor,Bool.zero_eq_false]
  · intro consequence
    have evaluated : seed.eval (fun _ => false) = true := (parityRows_exact ..).mpr rfl
    have bad := consequence _ evaluated
    simp [AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false] at bad

private def compactReadout :=
  let left := compact withLoose
  let right := compact withBalanced
  (leastPadding (withLoose,none),withLoose.length,left.length,left == seed,
   leastPadding (withBalanced,none),withBalanced.length,right.length,right == seed ++ balanced)

#guard compactReadout == (1,8,4,true,1,10,6,true)
#eval compactReadout

private def contrastReadout :=
  (CNFPinHall.trim (withBalanced,[]) == seed,ScopePeel.AffineFeedback.raw withLoose,
    ScopePeel.AffineFeedback.raw withBalanced,run withLoose,run withBalanced)

#guard contrastReadout == (true,none,none,some true,some true)
#eval contrastReadout

private def contradiction : CNF Nat := [[(0,true)],[(0,false)]] ++ loose

private def contradictionReadout := ((compact contradiction).length,run contradiction)

#guard contradictionReadout == (2,some false)
#eval contradictionReadout

#print axioms affine_contrast

end CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency.Controls
