import ResidualAffinePhaseMaskPlaneSolver
import ResidualAffinePhaseMaskSeedBinaryControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PlaneWords.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open SeedBinary.Controls (core)

def frame (source : Bool) : Equations :=
  [⟨[1,1],false⟩,⟨[2,2],false⟩,⟨[3,3],false⟩,
   ⟨[1,4,5],source⟩,⟨[2,6,7],source⟩,⟨[3,4,5,6,7],source⟩]

def family (conflict : Bool) : Query := (frame false,core conflict)

def original (conflict : Bool) : Query :=
  (frame true,(core conflict).map (List.map fun l => (l.1,!l.2)))

def probe (conflict : Bool) : Probe := (Hardness.lift (original conflict),(0,true))

theorem source_live (conflict : Bool) : Satisfiable (probe conflict).1 := by
  refine ⟨fun _ => true,?_,Hardness.high_model (original conflict).2⟩
  intro e he
  change e ∈ frame true at he
  simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 16000
set_option maxHeartbeats 11000000

theorem selected_two_directions (b : Bool) :
    let q := family b
    let p := prepare (denials q.2 (SeedBinary.data (SeedBinary.extend q)))
    p.2.1.length = 2 ∧ full p.2.1 = true := by
  cases b <;> decide +kernel

theorem unchanged_coordinates_decline (b : Bool) : SeedBinary.compile (family b) = none := by
  cases b <;> decide +kernel

theorem previous_entry_declines (b : Bool) : SeedBinary.tryMask (probe b) = none := by
  cases b <;> decide +kernel

theorem new_entry_decides :
    tryMask (probe true) = some false ∧ tryMask (probe false) = some true := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem actual_pin : prune (probe false) = pinState (probe false).1 0 false := by decide +kernel

def overlappingPlanes : Denials :=
  [[⟨[0,1],false⟩,⟨[1],false⟩],[⟨[0,1],true⟩,⟨[2],false⟩]]

theorem overlapping_dictionary_decides :
    (prepare overlappingPlanes).2.1.length = 3 ∧
    (translate overlappingPlanes).map TwoSAT.solve = some true := by
  refine ⟨?_,?_⟩ <;> decide +kernel

def conflictingPlanes : Denials :=
  [[⟨[0],false⟩,⟨[3],false⟩],[⟨[0],false⟩,⟨[4],false⟩],
   [⟨[1],false⟩,⟨[5],false⟩],[⟨[1],false⟩,⟨[6],false⟩],
   [⟨[0,1],false⟩,⟨[7],false⟩],[⟨[0,1],false⟩,⟨[8],false⟩]]

theorem incompatible_dictionary_declined :
    full (prepare conflictingPlanes).2.1 = false ∧ translate conflictingPlanes = none := by
  refine ⟨?_,?_⟩ <;> decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PlaneWords.Controls
