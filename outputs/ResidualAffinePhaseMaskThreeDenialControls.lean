import ResidualAffinePhaseMaskThreeDenialSolve
import ResidualAffinePhaseMaskCollectiveDenialControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open Cofactor (Assignment)
open SharedAffineDenialReplay (build)

set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

def mixed : CNF Nat := [[(1,true)],[(1,false),(2,true)],[(1,false),(2,false)]]

def withNames (q : Query) : Query := (SeedBinary.extend q,q.2)

theorem mixed_ranks : mixed.map (fun c => (AffineRelativeBasis.select [] (AffineClauseVolume.deny c)).length) = [1,2,2] :=
  by decide +kernel

theorem mixed_needs_three : CollectiveDenial.detects (build (withNames ([],mixed)).1,mixed) = false ∧
    detects (withNames ([],mixed)) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

def lost : CNF Nat := [[(1,true)],[(1,false),(2,true)],[(1,false),(2,true)]]

theorem mixed_flip_escapes : detects (withNames ([],lost)) = false ∧ lost.Satisfiable := by
  refine ⟨by decide +kernel,fun _ => true,?_⟩
  decide +kernel

def aliased : Query :=
  ([⟨[1,2],false⟩],[[(1,true)],[(2,true)],[(1,false),(3,true)],[(2,false),(3,false)]])

theorem equivalent_pivots_share :
    let q := withNames aliased
    let tags := q.2.map (fun c => label (build q.1,c))
    (tags.filterMap Prod.snd).length = 2 ∧ (unique (tags.filterMap Prod.snd)).length = 1 ∧
      detects q = true := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

def needsThree : Query := CollectiveDenial.Controls.parityInput

theorem parity_reduces : contract needsThree = (needsThree.1,CollectiveDenial.Controls.three) := by decide +kernel

def quadrants : CNF Nat :=
  [[(1,true),(2,true)],[(1,true),(2,false)],[(1,false),(2,true)],[(1,false),(2,false)]]

theorem four_without_half : detects (withNames ([],quadrants)) = false ∧
    quadrants.map (fun c => (AffineRelativeBasis.select [] (AffineClauseVolume.deny c)).length) = [2,2,2,2] :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem four_cover (a : Assignment) : quadrants.eval a = false := by
  cases x : a 1 <;> cases y : a 2 <;> simp [quadrants,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y]

def corner : Row := [(1,true),(2,true)]
def firstSide : CNF Nat :=
  [[(1,false),(2,true)],[(1,false),(2,false),(3,true)],[(1,false),(2,false),(3,false)]]
def secondSide : CNF Nat := [[(1,true),(2,false),(3,true)],[(1,true),(2,false),(3,false)]]
def separateBudget : CNF Nat := corner :: firstSide ++ secondSide

theorem separate_side_checks :
    detects (withNames ([AffineClauseLearning.pin (1,true)],firstSide)) = true ∧
    detects (withNames ([AffineClauseLearning.pin (1,false),AffineClauseLearning.pin (2,true)],secondSide)) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem joint_budget_requires_six {f : CNF Nat} (uses : f ⊆ separateBudget)
    (covers : ∀ a : Assignment, f.eval a = false) : 6 ≤ f.length := by
  let models := (List.range 8).map (fun n : Nat => fun i : Nat => n.testBit (i-1))
  have separated : separateBudget.all (fun r =>
      models.any (fun a => CNF.eval a (separateBudget.filter (· != r)))) = true := by decide +kernel
  have all : separateBudget ⊆ f := by
    intro r hr
    by_contra absent
    obtain ⟨a,_,outside⟩ := List.any_eq_true.mp (List.all_eq_true.mp separated r hr)
    have full : f.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp outside c (List.mem_filter.mpr
        ⟨uses hc,by simp [show c ≠ r from fun eq => absent (eq ▸ hc)]⟩)
    exact Bool.false_ne_true ((covers a).symm.trans full)
  have included : separateBudget.toFinset ⊆ f.toFinset := fun c hc => List.mem_toFinset.mpr (all (List.mem_toFinset.mp hc))
  have size : separateBudget.toFinset.card = 6 := by decide +kernel
  have lower := (Finset.card_le_card included).trans (List.toFinset_card_le f)
  simpa only [size] using lower

def target : Row := [(1,true)]
def pivot : Row := [(2,true)]
def low : Row := [(2,false),(3,true)]
def high : Row := [(4,false),(3,false)]
def extra : Row := [(4,true),(5,true),(6,true)]

def counted : Query :=
  ([⟨[1,2,4],false⟩,⟨[1,3,5],false⟩],[target,pivot,low,high,extra])

theorem old_sweep_retains_target :
    CollectiveDenial.contract counted = (counted.1,[target,pivot,low,extra]) := by decide +kernel

theorem new_sweep_removes_target : contract counted = (counted.1,[pivot,low,high,extra]) := by decide +kernel

theorem additional_counting_coverage :
    AffineClauseVolume.BoundedOverlap.solve (CollectiveDenial.contract counted) = none ∧
      AffineClauseVolume.BoundedOverlap.solve (contract counted) = some true := by
  rw [old_sweep_retains_target,new_sweep_removes_target]
  exact ⟨by decide +kernel,by decide +kernel⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial.Controls
