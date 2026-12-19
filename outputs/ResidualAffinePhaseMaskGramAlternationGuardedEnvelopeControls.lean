import ResidualAffinePhaseMaskGramAlternationGuardedEnvelopeNative
import ResidualAffinePhaseMaskGramAlternationGuardedCycles

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open Guarded.Cycles (tagged)
open Implication.Cycle (ring)

set_option maxRecDepth 17000
set_option maxHeartbeats 3200000

def reverseArcs : CNF Nat :=
  [[(1,false),(0,true)],[(2,false),(1,true)],[(3,false),(2,true)],[(0,false),(3,true)]]

def remaining : Row := [(5,true),(6,true),(7,true)]

def stubborn : Query := ([],tagged (ring 4) 4 true ++ tagged reverseArcs 4 false ++ [remaining])

def oneSided : Query := ([],tagged (ring 4) 4 true ++ [remaining])

def common : Equations := [⟨[0,1],false⟩,⟨[0,2],false⟩,⟨[0,3],false⟩]

theorem both_phases_unfinished :
    phase stubborn 4 false = none ∧ phase stubborn 4 true = none := by
  decide +kernel

theorem recovers_common : same (atGuard stubborn 4) common = true := by
  decide +kernel

theorem sweep_strictly_strengthens : sweep stubborn ≠ stubborn := by
  intro fixed
  have used : 4 ∈ stubborn.2.distinctVars := by decide +kernel
  let a : Assignment := fun v => v == 1
  have initial : stubborn.1.Holds a := by simp [stubborn,AffineSystem.Holds]
  have found := (sweep_fixed_iff stubborn).mp fixed 4 used a initial
  have learned := (same_exact ..).mp recovers_common a |>.mp found
  have first := learned ⟨[0,1],false⟩ List.mem_cons_self
  simp [a,AffineEquation.Holds,Bool.add_eq_xor] at first

theorem one_sided_unfinished :
    phase oneSided 4 false = none ∧ phase oneSided 4 true = none := by
  decide +kernel

theorem one_sided_no_shared_row : same (atGuard oneSided 4) ([] : Equations) = true := by
  decide +kernel

#guard (Guarded.decide stubborn).isNone
#guard Envelope.decide stubborn == some true
#guard ((RankOneClosure.close (refineFrame stubborn)).2 == [remaining])

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope.Controls
