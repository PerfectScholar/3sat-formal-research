import ResidualAffinePhaseMaskImplicationCriterion
import ResidualAffinePhaseMaskPairConfluence

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ImplicationAbsorption.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 25000
set_option maxHeartbeats 30000000

def flipped : Query := ([],[[(1,false),(2,true)],[(2,false),(3,true)],[(3,false),(1,false)]])

theorem triangle_absorbed : (compress PairHalf.Saturation.triangle).2 = [] := by decide +kernel

theorem flipped_residual : (compress flipped).2 = [[(2,false),(3,true)]] := by decide +kernel

theorem flipped_nonaffine : ¬ AffineModels flipped.2 := by
  have width : ∀ r ∈ flipped.2, r.length ≤ 2 := by
    intro r used
    simp only [flipped,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> decide
  have nonempty : (convert (GuardImplicationTable.build flipped.2,flipped.2)).2 ≠ [] := by decide +kernel
  exact fun claims => nonempty ((affine_iff_absorbed width).mp claims)

def path : CNF Nat := [[(2,false),(3,true)],[(3,false),(1,true)]]
def joined : Query := ([⟨[1,2,4],false⟩,⟨[4],false⟩],path)
def broken : Query := ([],path)

theorem affine_connection : (compress broken).2 = path ∧ (compress joined).2 = [] :=
  ⟨by decide +kernel,by decide +kernel⟩

def rail (v a b : Nat) (last : Bool) : CNF Nat :=
  [[(v,true),(a,true)],[(a,false),(b,true)],[(b,false),(v,last)]]

def body (b : Bool) : CNF Nat :=
  rail 1 10 11 true ++ rail 2 12 13 true ++ rail 3 14 15 b ++
  [[(1,true),(4,true)],[(1,true),(5,true)],[(2,true),(6,true)],[(2,true),(7,true)],
   [(3,true),(8,true)],[(3,true),(9,true)]]

def probe (b : Bool) : Probe :=
  (Hardness.lift ([⟨[1,2,3],true⟩],(body b).map (List.map fun l => (l.1,!l.2))),(0,true))

def base : Equations := [⟨[0],true⟩,⟨[1,2,3],false⟩]
def mixed (b : Bool) : Query := (base,body b)

private def positives (ns : List Nat) : Equations := ns.map fun v => AffineClauseLearning.pin (v,true)

def compressed (b : Bool) : Query :=
  if b then
    (positives [1,1,2,2,3,3,1,1,2,2,3,3] ++ base,
      [[(10,false),(11,true)],[(12,false),(13,true)],[(14,false),(15,true)]])
  else
    (positives [1,1,2,2] ++ [⟨[3,14],true⟩,⟨[14,15],false⟩,⟨[15,3],true⟩] ++ positives [1,1,2,2] ++ base,
      [[(10,false),(11,true)],[(12,false),(13,true)],[(3,true),(8,true)],[(3,true),(9,true)]])

theorem source_live (b : Bool) : Satisfiable (probe b).1 := by
  refine ⟨fun _ => true,?_,Hardness.high_model _⟩
  intro e he
  change e ∈ ([⟨[1,2,3],true⟩] : Equations) at he
  obtain rfl := List.mem_singleton.mp he
  rfl

theorem mask_compiles (b : Bool) : compileMixed (probe b) = mixed b := by cases b <;> decide +kernel

theorem mask_compresses (b : Bool) : compress (mixed b) = compressed b := by cases b <;> decide +kernel

theorem masks_pair_fixed (b : Bool) : PairHalf.Saturation.Fixed (mixed b) := by
  apply (PairHalf.Saturation.advance_none (mixed b)).mp
  cases b <;> decide +kernel

private theorem masks_pair_close (b : Bool) : PairHalf.Saturation.close (mixed b) = mixed b := by
  unfold PairHalf.Saturation.close
  rw [(PairHalf.Saturation.tick_rounds _ _).1,
    Function.iterate_fixed ((PairHalf.Saturation.step_fixed _).mpr (masks_pair_fixed b))]

theorem prior_masks_decline (b : Bool) : PairHalf.Saturation.tryMask (probe b) = none := by
  unfold PairHalf.Saturation.tryMask PairHalf.Saturation.solve
  rw [mask_compiles,masks_pair_close]
  cases b <;> decide +kernel

theorem masks_decided : tryMask (probe true) = some false ∧ tryMask (probe false) = some true := by
  have neg : PairHalf.Saturation.solve (compressed true) = some false := by decide +kernel
  have pos : PairHalf.Saturation.solve (compressed false) = some true := by decide +kernel
  simp [tryMask,mask_compiles,solve,mask_compresses,neg,pos]

theorem actual_pin : prune (probe false) = pinState (probe false).1 0 false := by
  simp only [prune,masks_decided.2,beq_self_eq_true,ite_true]
  rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ImplicationAbsorption.Controls
