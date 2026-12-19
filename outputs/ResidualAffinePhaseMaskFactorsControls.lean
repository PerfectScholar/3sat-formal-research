import ResidualAffinePhaseMaskFactors

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations Eqn)
open AffineClauseVolume (Satisfiable)

def board : Equations :=
  [⟨[1,2],false⟩,⟨[3,4],false⟩,⟨[5,6],false⟩,⟨[1,2,3,4],false⟩,⟨[3,4,5,6],false⟩]

def residual (conflict : Bool) : CNF Nat :=
  [[(1,true),(2,true)],[(3,true),(4,true)],[(5,true),(6,true)],[(1,!conflict),(2,false)]]

def family (conflict : Bool) : Query := (board,residual conflict)

def coupled : Query := (⟨[1,3],false⟩ :: board,residual false)

def countCuts (q : Query) : Nat :=
  let q' := observed q
  (passes q'.1 (ClosedComponentSqueeze.components q'.2)).length

def rawSupport (q : Query) : CNF Nat :=
  q.2 ++ q.1.map fun e => e.vars.map fun v => (v,true)

theorem same_support : (family false).2.map (List.map Prod.fst) = (family true).2.map (List.map Prod.fst) := rfl

set_option maxHeartbeats 7000000
set_option maxRecDepth 15000

theorem raw_connected (conflict : Bool) : (ClosedComponentSqueeze.components (rawSupport (family conflict))).length = 1 := by
  cases conflict <;> decide +kernel

theorem all_independent_cuts (conflict : Bool) : countCuts (family conflict) = 3 := by
  cases conflict <;> decide +kernel

theorem genuine_coupling_blocks_two : countCuts coupled = 1 := by decide +kernel

theorem old_declines (conflict : Bool) : AffineClauseVolume.BoundedOverlap.solve (family conflict) = none := by
  cases conflict <;> decide +kernel

theorem packets_decide : solve (family false) = some true ∧ solve (family true) = some false := by
  refine ⟨?_,?_⟩ <;> decide +kernel

def probe (conflict : Bool) : Probe := (Hardness.lift (family conflict),(0,true))

theorem probe_raw_connected (conflict : Bool) :
    (ClosedComponentSqueeze.components (rawSupport (probe conflict).1)).length = 1 := by
  cases conflict <;> decide +kernel

theorem probe_three_cuts (conflict : Bool) : countCuts (compileMixed (probe conflict)) = 3 := by
  cases conflict <;> decide +kernel

theorem scope_probe_has_model (conflict : Bool) : Satisfiable (probe conflict).1 := by
  refine ⟨fun _ => true,?_,Hardness.high_model (residual conflict)⟩
  change board.Holds (fun _ => true)
  intro e used
  simp only [board,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem old_probe_declines (conflict : Bool) : PhaseTransfer.Exact.tryMask (probe conflict) = none := by
  cases conflict <;> decide +kernel

theorem probe_decides : tryMask (probe false) = some true ∧ tryMask (probe true) = some false := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem good_probe_cut : prune (probe false) = pinState (probe false).1 0 false := by
  have yes := probe_decides.1
  unfold prune
  rw [yes]
  rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Controls
