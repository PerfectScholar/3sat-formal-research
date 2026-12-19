import ResidualAffinePhaseMaskSeparatorSolver

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator.Controls

open Cslib.Logic.PL
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)

def frame : Equations :=
  [⟨[1,2],false⟩,⟨[1,3],false⟩,⟨[2,3],false⟩,⟨[4],true⟩]

def family (sign : Bool) : Query :=
  (frame,[[(1,true),(2,true)],[(1,true),(6,true)],[(3,sign),(4,false)],[(3,true),(5,true)]])

def probe (sign : Bool) : Probe := (Hardness.lift (family sign),(0,true))

theorem same_support : (family true).2.map (List.map Prod.fst) = (family false).2.map (List.map Prod.fst) := rfl

theorem original_probes_live (sign : Bool) : Satisfiable (probe sign).1 := by
  refine ⟨fun _ => true,?_,Hardness.high_model (family sign).2⟩
  change frame.Holds (fun _ => true)
  intro e he
  simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 10000000
set_option maxRecDepth 15000

theorem redundant_bridge_count : (bridge frame [1,2]).length = 1 := by decide +kernel

theorem genuine_joint_component (sign : Bool) :
    let q := observed (compileMixed (probe sign))
    (Joint.groups (Joint.normalized q)).length = 1 := by
  cases sign <;> decide +kernel

theorem old_probe_declines (sign : Bool) : Joint.tryMask (probe sign) = none := by
  cases sign <;> decide +kernel

theorem discovered_rank_one_cuts (sign : Bool) :
    let q := observed (compileMixed (probe sign))
    (candidates q).map (fun cut => (cut.length,(bridge q.1 cut).length)) = [(3,1),(3,1)] := by
  cases sign <;> decide +kernel

theorem cuts_decide_opposite :
    direct 1 (compileMixed (probe true)) = some true ∧
    direct 1 (compileMixed (probe false)) = some false := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem actual_pin : prune (probe true) = pinState (probe true).1 0 false := by decide +kernel

theorem actual_no_mask : tryMask (probe false) = some false := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator.Controls
