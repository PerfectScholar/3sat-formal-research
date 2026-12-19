import ResidualAffinePhaseMaskPairHalfSolver

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)

def frame (source : Bool) : Equations :=
  [⟨[1,2,3],source⟩,⟨[10,11],false⟩,⟨[12,13],false⟩,⟨[14,15],false⟩]

def body (conflict : Bool) : CNF Nat :=
  [[(1,true),(10,true)],[(1,true),(11,false)],[(2,true),(12,true)],[(2,true),(13,false)],
   [(3,true),(14,true)],[(3,conflict),(15,false)],
   [(1,true),(4,true)],[(1,true),(5,true)],[(2,true),(6,true)],[(2,true),(7,true)],
   [(3,true),(8,true)],[(3,true),(9,true)]]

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

set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

theorem overlap_declined :
    inspect ([],([(1,true),(2,true)],[(1,true),(3,true)])) = none := by decide +kernel

theorem disjoint_different_directions_declined :
    let p : Equations × Pair := ([],([(1,true),(2,true)],[(1,false),(3,true)]))
    AffineClauseVolume.compatibleDenials p = false ∧ inspect p = none := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem single_step_stalls (b : Bool) : RankOneClosure.step (family b) = family b := by
  cases b <;> decide +kernel

theorem pair_fuses_to_pin :
    inspect (frame false,([(1,true),(10,true)],[(1,true),(11,false)])) =
      some (AffineClauseLearning.pin (1,true)) := by decide +kernel

theorem prior_mask_declines (b : Bool) : RankOneClosure.tryMask (probe b) = none := by
  have fixed (flag : Bool) :
      RankOneClosure.step (compileMixed (probe flag)) = compileMixed (probe flag) := by
    cases flag <;> decide +kernel
  unfold RankOneClosure.tryMask RankOneClosure.solve RankOneClosure.close
  rw [Function.iterate_fixed (fixed b)]
  cases b <;> decide +kernel

theorem new_masks_decided :
    tryMask (probe true) = some false ∧ tryMask (probe false) = some true := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem actual_pin : prune (probe false) = pinState (probe false).1 0 false := by
  simp only [prune,new_masks_decided.2,beq_self_eq_true,ite_true]
  rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Controls
