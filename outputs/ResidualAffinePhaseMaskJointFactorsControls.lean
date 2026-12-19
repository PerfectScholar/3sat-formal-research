import ResidualAffinePhaseMaskJointFactors

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)

def frame : Equations := [⟨[1,2],false⟩,⟨[3,4],false⟩,⟨[1,2,3,4],false⟩]

def repeated (v : Nat) (b : Bool) : Row := [(v,b),(v,b)]

def family (second : Bool) : Query :=
  (frame,[repeated 1 true,repeated 3 true,repeated 2 second,repeated 4 true])

def probe (second : Bool) : Probe := (Hardness.lift (family second),(0,true))

theorem same_support : (family true).2.map (List.map Prod.fst) = (family false).2.map (List.map Prod.fst) := rfl

theorem original_probes_live (second : Bool) : Satisfiable (probe second).1 := by
  refine ⟨fun _ => true,?_,Hardness.high_model (family second).2⟩
  change frame.Holds (fun _ => true)
  intro e he
  simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 7000000
set_option maxRecDepth 15000

theorem raw_frame_connects (b : Bool) : (groups (family b)).length = 1 := by
  cases b <;> decide +kernel

theorem each_single_cut_fails (b : Bool) :
    let q := observed (compileMixed (probe b))
    passes q.1 (ClosedComponentSqueeze.components q.2) = [] := by
  cases b <;> decide +kernel

theorem previous_probe_declines (b : Bool) : Factors.tryMask (probe b) = none := by
  cases b <;> decide +kernel

theorem recovered_pairs (b : Bool) :
    ((groups (normalized (observed (compileMixed (probe b))))).map List.length) = [2,2] := by
  cases b <;> decide +kernel

theorem direct_probe_answers :
    direct (compileMixed (probe true)) = some true ∧ direct (compileMixed (probe false)) = some false := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem actual_probe_cut : prune (probe true) = pinState (probe true).1 0 false := by decide +kernel

theorem actual_probe_no_mask : tryMask (probe false) = some false := by decide +kernel

theorem nullary_failures : solve (([⟨[],true⟩],[]) : Query) = some false ∧
    solve (([],[[]]) : Query) = some false := by
  refine ⟨?_,?_⟩ <;> decide +kernel

def triangle : Query := ([⟨[1,2,3],false⟩],[repeated 1 true,repeated 2 true,repeated 3 true])

private def triple (a b c : Bool) (v : Nat) : Bool := if v = 1 then a else if v = 2 then b else c

theorem triangle_pair_reads (x y : Bool) :
    (∃ a : Nat → Bool, triangle.1.Holds a ∧ a 1 = x ∧ a 2 = y) ∧
    (∃ a : Nat → Bool, triangle.1.Holds a ∧ a 1 = x ∧ a 3 = y) ∧
    (∃ a : Nat → Bool, triangle.1.Holds a ∧ a 2 = x ∧ a 3 = y) := by
  refine ⟨⟨triple x y (x ^^ y),?_,rfl,rfl⟩,
    ⟨triple x (x ^^ y) y,?_,rfl,rfl⟩,⟨triple (x ^^ y) x y,?_,rfl,rfl⟩⟩ <;>
    intro e he <;> have same := List.mem_singleton.mp he <;> subst e <;>
    cases x <;> cases y <;> rfl

theorem ternary_coupling_keeps_one_group : (groups (normalized triangle)).length = 1 := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.Controls
