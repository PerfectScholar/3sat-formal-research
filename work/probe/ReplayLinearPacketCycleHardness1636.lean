import ResidualLinearPacketCycleHardnessNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness.Replay

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

def shuffled : List (List Nat) := [[9,2,5],[5,9,2],[7,3,9]]

theorem normalizes_duplicate_supports :
    normalize shuffled = [[(2,true),(5,true),(9,true)],[(3,true),(7,true),(9,true)]] := by
  decide +kernel

def yesInput : CNF Nat := [[(9,true)],[(9,true),(80,false)]]
def noInput : CNF Nat := [[(9,true)],[(9,false)]]

private theorem yesInput_mem : yesInput ∈ ThreeSAT := by
  refine ⟨?_,⟨fun _ => true,by decide +kernel⟩⟩
  intro r hr
  simp only [yesInput,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> decide

private theorem noInput_not_mem : noInput ∉ ThreeSAT := by
  intro good
  obtain ⟨a,model⟩ := good.2
  cases h : a 9 <;> simp [noInput,CNF.eval_cons,Clause.eval_cons,h,Literal.eval] at model

theorem opposite_joint_answers : Satisfiable (cycleImage yesInput) ∧ ¬ Satisfiable (cycleImage noInput) :=
  ⟨(cycleImage_exact _).mpr yesInput_mem,fun yes => noInput_not_mem ((cycleImage_exact _).mp yes)⟩

theorem controls_ordinary_sat : (cycleImage yesInput).2.Satisfiable ∧ (cycleImage noInput).2.Satisfiable :=
  ⟨cycleImage_ordinary_sat _,cycleImage_ordinary_sat _⟩

theorem both_regular : Regular (cycleImage yesInput) ∧ Regular (cycleImage noInput) :=
  ⟨cycleImage_regular _,cycleImage_regular _⟩

private def single : CNF Nat := [[(0,true),(1,true),(2,true)]]

#eval ((wired NAE.PairedPivot.fanoWire single).length,
  (source NAE.PairedPivot.fanoWire single).length,
  (source NAE.PairedPivot.fanoWire [[]]).length)

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness.Replay
