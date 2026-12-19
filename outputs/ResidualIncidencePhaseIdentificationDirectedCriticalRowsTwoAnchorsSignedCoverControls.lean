import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 6800000

def leftGate (y : Nat) (s : Bool) : Rows :=
  [[(0,false),(y,s)],[(1,false),(y,s)],[(0,true),(1,true),(y,!s)]]

def rightGate (y : Nat) (s : Bool) : Rows :=
  [[(0,true),(y,!s)],[(1,true),(y,!s)],[(0,false),(1,false),(y,s)]]

def raw : Rows := leftGate 2 true ++ leftGate 3 false ++ rightGate 4 true ++ rightGate 5 false

def observed : List Card := cards (reports raw) raw.vars.dedup (0,1)

def zeroWord : Word := ((false,false),(false,false))
def andWord : Word := ((false,false),(false,true))
def secondWord : Word := ((false,false),(true,false))

theorem pure_same_word_stalls_at_pair :
    (let known := reports raw
     words.all fun word => decide ((SharedWord.members known raw.vars.dedup ((0,1),word)).length ≤ 1)) = true := by
  decide +kernel

theorem selects_two_signed_classes : observed.length = 4 ∧ (minimum observed).length = 2 := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem actual_plan_eliminates_two :
    ((plan (reports raw) raw.vars.dedup (0,1)).map (fun p => (p.1.length,(rewrite raw p.2).vars.dedup.length))) =
      some (2,4) := by
  exact beq_iff_eq.mp (by decide +kernel)

def candidateSlots (m : Masks) : List Slot := keys.filterMap (offer m)
def eitherLast : Masks := (((true,true),(true,false)),zeroWord)
def eitherThird : Masks := (((true,true),(false,true)),zeroWord)
def exactlyLast : Masks := (eitherLast.1,andWord)
def exactlyThird : Masks := (eitherThird.1,secondWord)

def uneven : List Card :=
  [(0,candidateSlots eitherLast),(1,candidateSlots eitherLast),
   (2,candidateSlots eitherThird),(3,candidateSlots eitherThird),
   (4,candidateSlots exactlyLast),(5,candidateSlots exactlyThird)]

def fan (w : Word) : Nat := (uneven.filter fun r => r.2.any fun s => s.1 == w).length

theorem largest_group_is_strict :
    fan zeroWord = 4 ∧ (keys.all fun k => (k == zeroWord) || decide (fan k < 4)) = true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem largest_first_costs_an_extra_group :
    (minimum uneven).length = 2 ∧ covers uneven [andWord,secondWord] = true ∧
      (keys.any fun w => covers uneven [zeroWord,w]) = false ∧
      covers uneven [zeroWord,andWord,secondWord] = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms pure_same_word_stalls_at_pair
#print axioms selects_two_signed_classes
#print axioms actual_plan_eliminates_two
#print axioms largest_group_is_strict
#print axioms largest_first_costs_an_extra_group

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Controls
