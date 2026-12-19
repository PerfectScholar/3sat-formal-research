import ResidualAffinePhaseMaskPairClosure

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)

def gate1 : Row := [(1,true),(4,true)]
def gate2 : Row := [(1,true),(4,false)]
def next1 : Row := [(1,false),(2,true),(5,true)]
def next2 (split : Bool) : Row := [(1,false),(2,true),(5,!split)]
def last1 : Row := [(2,false),(3,true),(6,true)]
def last2 : Row := [(2,false),(3,true),(6,false)]
def plain (split : Bool) : Query := ([],[gate1,gate2,next1,next2 split,last1,last2])

set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

theorem second_pair_initially_misses : inspect ([],(next1,next2 true)) = none := by decide +kernel

theorem second_pair_after_first (split : Bool) :
    inspect ((step (plain split)).1,(next1,next2 split)) =
      if split then some (AffineClauseLearning.pin (2,true)) else none := by
  cases split <;> decide +kernel

theorem cascade_three_pairs :
    (List.range 4).map (fun n => (step^[n] (plain true)).2.length) = [6,4,2,0] := by decide +kernel

theorem matched_stalls :
    (List.range 4).map (fun n => (step^[n] (plain false)).2.length) = [6,4,4,4] := by decide +kernel

def maskBoard : Equations :=
  [⟨[1,2,3],true⟩,⟨[10,11,16],true⟩,⟨[12,13],false⟩,⟨[14,15],false⟩,⟨[17,18],false⟩]

def maskBody (conflict : Bool) : CNF Nat :=
  [[(16,true),(17,true)],[(16,true),(18,false)],
   [(1,true),(10,true)],[(1,true),(11,true)],[(2,true),(12,true)],[(2,true),(13,false)],
   [(3,true),(14,true)],[(3,conflict),(15,false)],
   [(1,true),(4,true)],[(1,true),(5,true)],[(2,true),(6,true)],[(2,true),(7,true)],
   [(3,true),(8,true)],[(3,true),(9,true)]]

def probe (conflict : Bool) : Probe :=
  (Hardness.lift (maskBoard,(maskBody conflict).map (List.map fun l => (l.1,!l.2))),(0,true))

def mixed (conflict : Bool) : Query :=
  ([⟨[0],true⟩,⟨[1,2,3],false⟩,⟨[10,11,16],false⟩,⟨[12,13],false⟩,⟨[14,15],false⟩,⟨[17,18],false⟩],
    maskBody conflict)

def delayedPair : Pair := ([(1,true),(10,true)],[(1,true),(11,true)])

theorem source_live (b : Bool) : Satisfiable (probe b).1 := by
  refine ⟨fun _ => true,?_,Hardness.high_model _⟩
  intro e he
  change e ∈ maskBoard at he
  simp only [maskBoard,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mask_compiles (b : Bool) : compileMixed (probe b) = mixed b := by
  cases b <;> decide +kernel

theorem mask_pair_unlocks (b : Bool) :
    inspect ((mixed b).1,delayedPair) = none ∧
    inspect ((step (mixed b)).1,delayedPair) = some (AffineClauseLearning.pin (1,true)) := by
  cases b <;> exact ⟨by decide +kernel,by decide +kernel⟩

private theorem prior_single_fixed (b : Bool) : RankOneClosure.step (mixed b) = mixed b := by
  cases b <;> decide +kernel

private theorem prior_post_pair_single_fixed (b : Bool) :
    RankOneClosure.step (fuse (mixed b)) = fuse (mixed b) := by
  cases b <;> decide +kernel

theorem prior_masks_decline (b : Bool) : PairHalf.tryMask (probe b) = none := by
  unfold PairHalf.tryMask PairHalf.solve RankOneClosure.solve RankOneClosure.close
  rw [mask_compiles,Function.iterate_fixed (prior_single_fixed b),
    Function.iterate_fixed (prior_post_pair_single_fixed b)]
  cases b <;> decide +kernel

theorem masks_empty (b : Bool) : (close (compileMixed (probe b))).2 = [] := by
  rw [mask_compiles,close,(tick_rounds _ _).1]
  cases b <;> decide +kernel

theorem masks_decided : tryMask (probe true) = some false ∧ tryMask (probe false) = some true := by
  unfold tryMask
  rw [mask_compiles,mask_compiles]
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem actual_pin : prune (probe false) = pinState (probe false).1 0 false := by
  simp only [prune,masks_decided.2,beq_self_eq_true,ite_true]
  rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation.Controls
