import ResidualThreeGuardMatchingRecognition
import ResidualLinearThreePinBinaryControls

namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Controls

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardMiddleCut

set_option maxHeartbeats 750000

def move (right : Bool) (l : Literal Nat) : Literal Nat :=
  if 3 ≤ l.1 then (l.1 + (if right then 20 else 0),l.2)
  else (l.1,if right && l.1 == 0 then !l.2 else l.2)

def block (right changed : Bool) : CNF Nat :=
  (ThreePin.lift (ThreePin.Controls.edges changed)).map (fun r => r.map (move right))

def core : CNF Nat := [[(1,false)],[(2,false)]]
def network (changed : Bool) : Distributed.Network := (core,[block false false,block true changed])

def leftRow : Clause Nat := [(0,true),(1,true),(2,true)]
def rightRow : Clause Nat := [(0,false),(1,true),(2,true)]

theorem same_supports : (Distributed.formula (network false)).map (List.map Prod.fst) =
    (Distributed.formula (network true)).map (List.map Prod.fst) := rfl

theorem found_ports (changed : Bool) :
    Distributed.boundary (network changed) (block false false) = [0,1,2] ∧
    Distributed.boundary (network changed) (block true changed) = [0,1,2] := by
  cases changed <;> decide +kernel

private theorem leftReport : project (block false false,[0,1,2]) = some [leftRow] := by decide +kernel

private theorem rightReport (changed : Bool) :
    project (block true changed,[0,1,2]) = some (if changed then [] else [rightRow]) := by
  cases changed <;> decide +kernel

theorem reduced (changed : Bool) :
    compile (network changed) = some (core ++ [leftRow] ++ if changed then [] else [rightRow]) := by
  change assemble (core,[project (block false false,Distributed.boundary (network changed) (block false false)),
    project (block true changed,Distributed.boundary (network changed) (block true changed))]) = _
  rw [(found_ports changed).1,(found_ports changed).2,leftReport,rightReport]
  cases changed <;> rfl

theorem signs_control_global_result :
    ¬ (Distributed.formula (network false)).Satisfiable ∧ (Distributed.formula (network true)).Satisfiable := by
  constructor
  · intro yes
    obtain ⟨a,model⟩ := (compile_sat (reduced false)).mpr yes
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      simp [core,leftRow,rightRow,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2] at model
  · exact (compile_sat (reduced true)).mp ⟨fun v => v == 0,by decide +kernel⟩

def parallelRows : CNF Nat := [[(0,true),(3,true),(4,false)],[(1,false),(3,false),(4,true)]]

theorem accepts_cross_guard_overlap :
    project (parallelRows,[0,1]) = some [] ∧ ¬ HornPair.LinearThree parallelRows := by
  refine ⟨by decide +kernel,?_⟩
  intro shape
  have small := shape.2 [(0,true),(3,true),(4,false)] (by decide) [(1,false),(3,false),(4,true)]
    (by decide) (by decide)
  have big : (DistinctSupports.support ([(0,true),(3,true),(4,false)] : Clause Nat) ∩
      DistinctSupports.support ([(1,false),(3,false),(4,true)] : Clause Nat)).card = 2 := by decide +kernel
  omega

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Controls
