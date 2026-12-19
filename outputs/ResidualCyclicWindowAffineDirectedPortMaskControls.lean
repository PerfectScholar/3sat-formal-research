import ResidualCyclicWindowAffineDirectedPortMaskRepair
import ResidualCyclicWindowAffinePortSymmetryControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

def guardedBit (x y : Nat) : CNF Nat := [[(x,true),(y,true)],[(x,false),(y,true)]]

theorem guardedBit_exact (x y : Nat) (a : Nat → Bool) :
    (guardedBit x y).eval a = true ↔ a y = true := by
  cases hx : a x <;> cases hy : a y <;>
    simp [guardedBit,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy]

/-- Each of the three parity coordinates occurs in two ordinary rows.
The rows force separate anchors, leaving the parity coordinates free in the
ordinary projection. Pinning one coordinate still permits an affine flip. -/
def shielded : State :=
  ([⟨[0,1,2],false⟩,⟨[3],true⟩,⟨[4],true⟩,⟨[5],true⟩],
    guardedBit 0 3 ++ guardedBit 1 4 ++ guardedBit 2 5)

def affineOnly : State := ([],[[(0,true),(3,true)],[(1,false),(2,true)]])

theorem shielded_width : ∀ r ∈ shielded.2,r.length ≤ 2 := by
  intro r hr
  simp only [shielded,guardedBit,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem shielded_models (a : Nat → Bool) :
    shielded.2.eval a = true ↔ a 3 = true ∧ a 4 = true ∧ a 5 = true := by
  unfold shielded
  simp only [CNF.eval_append,Bool.and_eq_true,guardedBit_exact]
  tauto

theorem shielded_uniform : Uniform shielded (0,true) := by
  let d (v : Nat) := v == 0 || v == 1
  refine ⟨d,rfl,?_,?_⟩
  · intro e he
    simp only [shielded,PortSymmetry.Repair.Homogeneous.directions,List.map_cons,List.map_nil,
      List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl
  · intro a model
    obtain ⟨at3,at4,at5⟩ := (shielded_models a).mp ((source_model ..).mp model).2
    apply (shielded_models _).mpr
    exact ⟨by simpa [PortSymmetry.translate,d,Bool.add_eq_xor] using at3,
      by simpa [PortSymmetry.translate,d,Bool.add_eq_xor] using at4,
      by simpa [PortSymmetry.translate,d,Bool.add_eq_xor] using at5⟩

theorem shielded_no_symmetry : PortSymmetry.Repair.movable shielded (0,true) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨d,_,stable,flip⟩ := (PortSymmetry.Repair.movable_exact shielded_width (0,true)).mp yes
  let a (v : Nat) := (v == 3 && d 3) || v == 4 || v == 5
  have keep : (PortSymmetry.Repair.retained shielded.2 (0,true)).eval a = true := by
    change (show CNF Nat from [[(0,false),(3,true)]] ++ guardedBit 1 4 ++ guardedBit 2 5).eval a = true
    simp [CNF.eval_append,CNF.eval_cons,guardedBit_exact,Clause.eval_cons,Clause.eval_nil,Literal.eval,a]
  have bad := (CNF.eval_eq_true_iff ..).mp (stable a keep) [(0,false),(3,true)] (by decide)
  change d 0 = true at flip
  have on : PortSymmetry.translate d a 0 = true := by simp [PortSymmetry.translate,a,flip,Bool.add_eq_xor]
  have off : PortSymmetry.translate d a 3 = false := by simp [PortSymmetry.translate,a,Bool.add_eq_xor]
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,on,off] at bad

theorem fixed_anchor_no_uniform : ¬ Uniform shielded (3,true) := by
  rintro ⟨d,flip,kern,_⟩
  have pin := kern ⟨[3],false⟩ (by decide)
  have off : d 3 = false := (AffineClauseVolume.pin_holds d (3,false)).mp pin
  exact Bool.false_ne_true (off.symm.trans flip)

#print axioms shielded_uniform
#print axioms shielded_no_symmetry
#print axioms fixed_anchor_no_uniform

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.Controls
