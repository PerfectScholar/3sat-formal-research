import ResidualAffinePhaseTransferExactHardness
import ResidualAffinePhaseTransferControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseLearning (pin)
open AffineClauseVolume (Satisfiable)

local notation "changed" => PhaseTransfer.Controls.changed

def changedProbe : Probe := (changed,(0,true))

theorem changed_compiled : compileMixed changedProbe = ([pin (0,true)],[[(1,true),(2,true)]]) := by
  rfl

theorem changed_affine_declines : detects changedProbe = false :=
  PhaseTransfer.Controls.changed_declines

theorem changed_mask_found : tryMask changedProbe = some true := by
  rw [tryMask,changed_compiled]
  decide +kernel

theorem changed_prune : prune changedProbe = pinState changed 0 false := by
  rw [prune,changed_mask_found]
  rfl

def positive : CNF Nat := [[(0,true)],[(0,true)]]
def negative : CNF Nat := [[(0,true)],[(0,false)]]

theorem reduction_same_board : (Hardness.reduce positive).1.1 = (Hardness.reduce negative).1.1 := rfl

theorem reduction_same_scopes :
    ((Hardness.reduce positive).1.2.map (List.map Prod.fst)) =
    ((Hardness.reduce negative).1.2.map (List.map Prod.fst)) := rfl

theorem reduction_both_live : Satisfiable (Hardness.reduce positive).1 ∧ Satisfiable (Hardness.reduce negative).1 :=
  ⟨Hardness.outputs_satisfiable positive,Hardness.outputs_satisfiable negative⟩

theorem reduction_positive : HasMask (Hardness.reduce positive) := by
  apply (Hardness.reduce_exact _).mpr
  refine ⟨?_,fun _ => true,by decide +kernel⟩
  intro r hr
  simp only [positive,List.mem_cons,List.not_mem_nil,or_false,or_self] at hr
  subst r
  decide

theorem reduction_negative : ¬HasMask (Hardness.reduce negative) := by
  intro mask
  obtain ⟨_,a,sat⟩ := (Hardness.reduce_exact _).mp mask
  cases h : a 0 <;> simp [negative,h] at sat

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Controls
