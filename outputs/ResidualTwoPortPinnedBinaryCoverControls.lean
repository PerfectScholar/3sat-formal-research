import ResidualTwoPortPinnedBinaryCoverCut

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19000
set_option maxHeartbeats 4300000

def pins (p q : Bool) : Rows := [[(0,p)],[(1,q)]]
def spare : Rows := [[(0,true),(1,false),(2,true)]]
def guardedSpare : Rows := pins false true ++ spare

theorem recovers_missing_phase_and_shrinks :
    TwoPort.summarize (spare,(0,1)) = some (some false) ∧
    TwoPort.cut (guardedSpare,(0,1)) = guardedSpare ∧
    tryPhase (prepared (spare,(0,1))) (false,true) = true ∧
    cut (guardedSpare,(0,1)) = pins false true ∧ best guardedSpare = some (pins false true) := by
  exact ⟨by decide +kernel,beq_iff_eq.mp (by decide +kernel),by decide +kernel,
    beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

def oneSided : Rows := [[(0,true),(1,true),(2,true)],[(2,false)]]
def guarded (p : Bool) : Rows := pins p p ++ oneSided

theorem equal_xor_does_not_identify_absolute_phases :
    tryPhase (prepared (oneSided,(0,1))) (false,false) = false ∧
    tryPhase (prepared (oneSided,(0,1))) (true,true) = true ∧
    cut (guarded false,(0,1)) = guarded false ∧ cut (guarded true,(0,1)) = pins true true := by
  exact ⟨by decide +kernel,by decide +kernel,beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

def pivotOrder : Rows :=
  [[(2,true),(3,true),(4,true)],[(3,true),(4,true),(2,true)],[(2,true),(4,true),(3,true)]]
def commonOrder : Rows := List.replicate 3 [(2,true),(3,true),(4,true)]

theorem pair_choices_still_matter_for_wide_interior :
    (∀ a : Nat → Bool,pivotOrder.eval a = commonOrder.eval a) ∧
    tryPhase (prepared (pivotOrder,(0,1))) (false,true) = false ∧
    tryPhase (prepared (commonOrder,(0,1))) (false,true) = true := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro a
  cases u : a 2 <;> cases v : a 3 <;> cases w : a 4 <;>
    simp [pivotOrder,commonOrder,List.replicate_succ,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Literal.eval,u,v,w]

#print axioms recovers_missing_phase_and_shrinks
#print axioms equal_xor_does_not_identify_absolute_phases
#print axioms pair_choices_still_matter_for_wide_interior

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.Controls
