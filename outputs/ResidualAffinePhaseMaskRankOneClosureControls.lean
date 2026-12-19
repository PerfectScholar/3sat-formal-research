import ResidualAffinePhaseMaskRankOneCore

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.RankOneClosure.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)

def cascade : Query :=
  ([⟨[1,2],false⟩],[[(1,true),(2,true)],[(2,false),(3,true)],[(3,false),(4,true)]])

def frame (source : Bool) : Equations :=
  [⟨[1,2,3],source⟩,⟨[1,10],false⟩,⟨[2,11],false⟩,⟨[3,12],false⟩]

def body (conflict : Bool) : CNF Nat :=
  [[(1,true),(4,true)],[(1,true),(5,true)],[(2,true),(6,true)],[(2,true),(7,true)],
   [(3,true),(8,true)],[(3,true),(9,true)],[(1,true),(10,true)],[(2,true),(11,true)],
   [(3,conflict),(12,conflict)]]

def family (conflict : Bool) : Query := (frame false,body conflict)

def original (conflict : Bool) : Query :=
  (frame true,(body conflict).map (List.map fun l => (l.1,!l.2)))

def probe (conflict : Bool) : Probe := (Hardness.lift (original conflict),(0,true))

theorem source_live (conflict : Bool) : Satisfiable (probe conflict).1 := by
  refine ⟨fun _ => true,?_,Hardness.high_model (original conflict).2⟩
  intro e he
  change e ∈ frame true at he
  simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 17000
set_option maxHeartbeats 14000000

theorem rank_one_strictly_beyond_unit_scan :
    AffineUnitPropagation.step cascade = cascade ∧ (step cascade).2.length = 2 := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem cascade_three_passes :
    (step (step cascade)).2.length = 1 ∧ (close cascade).2 = [] := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem genuine_rank_two_remains : inspect ([],[(1,true),(2,true)]) = none := by decide +kernel

theorem prior_mask_declines (b : Bool) : PlaneWords.tryMask (probe b) = none := by
  cases b <;> decide +kernel

theorem new_mask_decides :
    tryMask (probe true) = some false ∧ tryMask (probe false) = some true := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem actual_pin : prune (probe false) = pinState (probe false).1 0 false := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.RankOneClosure.Controls
