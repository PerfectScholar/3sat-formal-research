import ResidualCyclicWindowAffinePathOrderSolver
import ResidualCyclicWindowAffineCutStreamControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PathOrder.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CutStream.Controls (chain)

set_option maxHeartbeats 2900000
set_option maxRecDepth 15500

def suggestedRanks (s : State) : Option (List Nat) :=
  (suggest s).map fun gs =>
    (List.range (gs.length + 1)).map fun i =>
      (CutStream.cutRows s.1 (gs.take i).flatten).length

theorem recovers_scrambled (bad : Bool) :
    suggestedRanks (chain true bad) = some [0,1,1,1,0] := by
  cases bad <;> decide +kernel

def paired : Rows := [⟨[0,1],false⟩,⟨[2,3],false⟩,⟨[4,5],false⟩]

def hiddenThird (extra : Bool) : State :=
  (if extra then paired ++ [⟨[0,2,4],true⟩] else paired,
    marks [0,1,2,3,4,5] ++ [[(0,false)],[(2,false)],[(4,false)]])

def linkView (s : State) : List Packet := links s.1 (charts s)

def coverage (s : State) : Bool := covers s.1 (reconstruction (charts s) (linkView s))

theorem same_pair_network :
    charts (hiddenThird true) = charts (hiddenThird false) ∧
      linkView (hiddenThird true) = linkView (hiddenThird false) := by
  decide +kernel

theorem reconstruction_detects_third :
    coverage (hiddenThird false) = true ∧ coverage (hiddenThird true) = false := by
  decide +kernel

theorem without_third_sat : Satisfiable (hiddenThird false) := by
  refine ⟨fun _ => false,?_,by decide⟩
  intro e he
  simp only [hiddenThird,paired,Bool.false_eq_true,ite_false,
    List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

theorem with_third_unsat : ¬ Satisfiable (hiddenThird true) := by
  rintro ⟨a,affine,body⟩
  have unit (v : Nat) (seen : [(v,false)] ∈ (hiddenThird true).2) : a v = false := by
    have hit := (CNF.eval_eq_true_iff ..).mp body [(v,false)] seen
    simpa [Clause.eval_cons,Literal.eval] using hit
  have x := unit 0 (by simp [hiddenThird])
  have y := unit 2 (by simp [hiddenThird])
  have z := unit 4 (by simp [hiddenThird])
  have row : a 0 + (a 2 + (a 4 + 0)) = true := affine ⟨[0,2,4],true⟩ (by simp [hiddenThird])
  rw [x,y,z] at row
  exact Bool.false_ne_true (show false = true from row)

#print axioms recovers_scrambled
#print axioms same_pair_network
#print axioms reconstruction_detects_third
#print axioms without_third_sat
#print axioms with_third_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PathOrder.Controls
