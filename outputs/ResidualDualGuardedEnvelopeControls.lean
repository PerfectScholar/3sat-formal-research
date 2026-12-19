import ResidualDualGuardedEnvelope

namespace CanonicalResidual.PinSummary.ExteriorScope.DualGuardedEnvelope.Controls

open Cslib.Logic.PL
open PhaseJoin Cofactor
open GuardComponents (Query splitRows)

set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

def packet : CNF Nat :=
  [[(0,false),(12,false),(13,true)],[(0,true),(11,true)],
   [(0,true),(1,true),(12,false)],[(0,true),(1,false),(11,false)]]

def cut : Query := (packet,[0,1])
def peerCut : Query := (packet,[11,12,13])
def prior : Clause Nat := [(0,true),(1,false)]
def exported : Clause Nat := [(12,false),(13,true)]
def gap : Assignment := fun v => v == 12

theorem first_public_fact : prior ∈ (rounds cut 1).1 := by decide +kernel

theorem comparison_before_feedback :
    refutes (swapRows (splitRows cut)) ((rounds cut 1).2,[]) exported = false ∧
    refutes (swapRows (splitRows cut)) ((rounds cut 1).2,(rounds cut 1).1) exported = true := by
  decide +kernel

theorem fact_at_round_two : exported ∈ (rounds cut 2).2 := by
  have member : exported ∈ (pools cut).2 := by decide +kernel
  change exported ∈ learn (swapRows (splitRows cut)) (pools cut).2 (rounds cut 1).swap
  exact List.mem_filter.mpr ⟨member,Bool.or_eq_true_iff.mpr (.inr comparison_before_feedback.2)⟩

theorem fact_at_fixed : exported ∈ (close cut).2 := by
  have fuel : 2 ≤ size (pools cut) := by decide +kernel
  have count : 2 + (size (pools cut)-2) = size (pools cut) := by omega
  have included := rounds_nested cut 2 (size (pools cut)-2)
  rw [count] at included
  exact included.2.subset fact_at_round_two

private theorem independent_stops :
    GuardedPrivateEnvelope.step (GuardedPrivateEnvelope.work peerCut)
      (GuardedPrivateEnvelope.rounds peerCut 1) = GuardedPrivateEnvelope.rounds peerCut 1 := by
  decide +kernel

private theorem independent_fixed_at_one :
    GuardedPrivateEnvelope.close peerCut = GuardedPrivateEnvelope.rounds peerCut 1 := by
  have positive : 1 ≤ (GuardedPrivateEnvelope.pool peerCut).length := by decide +kernel
  have count : (GuardedPrivateEnvelope.pool peerCut).length =
    ((GuardedPrivateEnvelope.pool peerCut).length-1)+1 := by omega
  calc
    GuardedPrivateEnvelope.close peerCut =
        GuardedPrivateEnvelope.rounds peerCut (((GuardedPrivateEnvelope.pool peerCut).length-1)+1) :=
      congrArg (GuardedPrivateEnvelope.rounds peerCut) count
    _ = GuardedPrivateEnvelope.rounds peerCut 1 := by
      have fixed := independent_stops
      unfold GuardedPrivateEnvelope.rounds at fixed ⊢
      rw [Function.iterate_add_apply,Function.iterate_fixed fixed]

theorem independent_keeps_gap :
    (GuardedPrivateEnvelope.close peerCut).eval gap = true ∧ exported.eval gap = false := by
  rw [independent_fixed_at_one]
  decide +kernel

theorem joint_excludes_gap : ((close cut).2).eval gap = false := by
  apply Bool.eq_false_of_not_eq_true
  intro all
  have yes := (CNF.eval_eq_true_iff ..).mp all exported fact_at_fixed
  exact Bool.noConfusion (independent_keeps_gap.2.symm.trans yes)

def opposed : CNF Nat := [[(0,true),(10,true)],[(0,false),(10,false)]]

theorem admit_sat : decideCut (opposed,[0]) = some true := by decide +kernel

theorem detect_unsat :
    decideCut (opposed ++ [[(0,true)],[(10,true)]],[0]) = some false := by decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.DualGuardedEnvelope.Controls
