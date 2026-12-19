import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelFixedOrder

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed.Controls

open Cslib.Logic.PL
open TwoTerminal (outsideRows)

set_option maxRecDepth 19500
set_option maxHeartbeats 2800000

def singleton0 : Rows := [[(0,true),(0,false)]]
def singleton1 : Rows := [[(1,true),(1,false)]]
def tautPair : Rows := singleton0 ++ singleton1

theorem unary_tautologies_split_terminal_forms :
    Erases tautPair singleton0 ∧ Erases tautPair singleton1 ∧
      areas singleton0 = [] ∧ areas singleton1 = [] ∧ singleton0 ≠ singleton1 ∧
      prepare tautPair = [] := by
  refine ⟨⟨[1],by decide +kernel, rfl⟩,⟨[0],by decide +kernel,rfl⟩,?_,?_,?_,?_⟩
  · exact beq_iff_eq.mp (by decide +kernel)
  · exact beq_iff_eq.mp (by decide +kernel)
  · intro equal
    have h := congrArg List.head? equal
    contradiction
  · exact beq_iff_eq.mp (by decide +kernel)

def leftPair : Rows := [[(0,true),(1,true)],[(0,false),(1,false)]]
def rightPair : Rows := [[(2,true),(3,true)],[(2,false),(3,false)]]
def independent : Rows := leftPair ++ rightPair

theorem two_genuine_pairs_converge :
    Erases independent leftPair ∧ Erases independent rightPair ∧
      prepare leftPair = [] ∧ prepare rightPair = [] ∧ prepare independent = [] := by
  refine ⟨⟨[2,3],by decide +kernel,rfl⟩,⟨[0,1],by decide +kernel,rfl⟩,?_,?_,?_⟩
  all_goals exact beq_iff_eq.mp (by decide +kernel)

#print axioms unary_tautologies_split_terminal_forms
#print axioms two_genuine_pairs_converge

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed.Controls
