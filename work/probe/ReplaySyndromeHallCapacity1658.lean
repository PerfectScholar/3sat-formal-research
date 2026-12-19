import AffineConditionalSyndromeHallCapacityNative
import AffineConditionalSyndromeDemandPairMatchingNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.HallCapacity.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 7000000
set_option maxRecDepth 16000

def row (a b c : Bool) : Clause Nat := [(0,a),(1,b),(2,c)]

def shared : CNF Nat :=
  [row false false false, row false false true, row false true false, row false true true,
    row true false false, row true false true, row true true false]

def noFormula : CNF Nat := shared ++ [row true true true]
def yesFormula : CNF Nat := shared ++ [row false false false]

theorem opposite_answers :
    ¬ RePair.HasSum (prepared noFormula) ∧ RePair.HasSum (prepared yesFormula) := by
  have no : ¬ noFormula.Satisfiable := by
    rintro ⟨a,sat⟩
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      simp [noFormula,shared,row,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2] at sat
  have yes : yesFormula.Satisfiable := by
    refine ⟨fun _ => false,?_⟩
    decide +kernel
  refine ⟨fun hit => no ((prepared_exact noFormula).mp hit).2,?_⟩
  exact (prepared_exact yesFormula).mpr ⟨by decide +kernel,yes⟩

def localPairs (q : Instance) : Bool :=
  (List.range 8).all fun j =>
    ([(0,1),(0,2),(1,2)] : List (Nat × Nat)).all fun p =>
      ([(false,false),(false,true),(true,false),(true,true)] : List (Bool × Bool)).all fun pattern =>
        DemandPairs.possible (q,(3*j+p.1,3*j+p.2),pattern)

theorem local_pairs_agree :
    MixedMatching.ordinary (prepared noFormula) = MixedMatching.ordinary (prepared yesFormula) ∧
      localPairs (prepared noFormula) = true ∧ localPairs (prepared yesFormula) = true := by
  decide +kernel

theorem pair_entry_declines :
    DemandPairs.accepts (prepared noFormula) = false ∧
      DemandPairs.accepts (prepared yesFormula) = false := by
  decide +kernel

#eval ((MixedMatching.ordinary (prepared noFormula)).length,
  (MixedMatching.exceptional (prepared noFormula)).length,
  localPairs (prepared noFormula),localPairs (prepared yesFormula),
  DemandPairs.accepts (prepared noFormula),DemandPairs.accepts (prepared yesFormula))

end BooleanWitnessAlgebra.Conditional.Syndrome.HallCapacity.Replay
