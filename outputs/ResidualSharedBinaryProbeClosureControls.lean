import ResidualSharedBinaryProbeClosure

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (Query accepts splitRows)
open GuardedPrivateEnvelope (PrivateBinary assume)
open ParallelBinaryPivotPackets (SplitRow)

set_option maxHeartbeats 200000
set_option maxRecDepth 22500
attribute [local irreducible] close DualGuardedEnvelope.close

def packet : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)]]
def cut : Query := (packet,[0])
def cross : Clause Nat := [(0,true),(1,true)]
def blank : Assignment := fun _ => false

theorem first_cross : cross ∈ rounds packet 1 := by decide +kernel

attribute [local irreducible] rounds DualGuardedEnvelope.rounds step in
theorem closed_cross : cross ∈ close packet := by
  have size_ : 1 ≤ (pool packet).length := by decide +kernel
  have count : 1 + ((pool packet).length-1) = (pool packet).length := by omega
  have nested := rounds_nested packet 1 ((pool packet).length-1)
  rw [count] at nested
  unfold close
  exact nested.subset first_cross

theorem blank_refused : (close packet).eval blank = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have falseClause : cross.eval blank = false := by decide +kernel
  exact Bool.noConfusion (falseClause.symm.trans ((CNF.eval_eq_true_iff ..).mp yes _ closed_cross))

private theorem accepts_of_eval (x a : Assignment) (model : packet.eval (blend cut.2 x a) = true) :
    accepts (splitRows cut) x a := by
  intro r used
  obtain ⟨s,seen,rfl⟩ := List.mem_map.mp used
  have holds := (CNF.eval_eq_true_iff ..).mp model s seen
  rwa [eval_blend,Bool.or_eq_true] at holds

theorem split_banks_allow_blank :
    (DualGuardedEnvelope.close cut).1.eval blank = true ∧ (DualGuardedEnvelope.close cut).2.eval blank = true := by
  have rightScan : (splitRows cut).all (fun (r : SplitRow) => decide (r.2.length ≤ 2)) = true := by decide +kernel
  have leftScan : (splitRows cut).all (fun (r : SplitRow) => decide (r.1.length ≤ 2)) = true := by decide +kernel
  have hidden : PrivateBinary (splitRows cut) := fun r used =>
    of_decide_eq_true (List.all_eq_true.mp rightScan r used)
  have front : PrivateBinary (DualGuardedEnvelope.swapRows (splitRows cut)) :=
    DualGuardedEnvelope.swap_binary fun r used => of_decide_eq_true (List.all_eq_true.mp leftScan r used)
  have left := DualGuardedEnvelope.rounds_sound hidden front (accepts_of_eval blank (fun v => v == 1)
    (by decide +kernel)) (DualGuardedEnvelope.size (DualGuardedEnvelope.pools cut))
  have right := DualGuardedEnvelope.rounds_sound hidden front (accepts_of_eval (fun v => v == 0) blank
    (by decide +kernel)) (DualGuardedEnvelope.size (DualGuardedEnvelope.pools cut))
  unfold DualGuardedEnvelope.close
  exact ⟨left.1,right.2⟩

theorem packet_certified_by_cross :
    certifies packet [cross] [] = true := by decide +kernel

theorem normal_entry_decides :
    solveWith 0 [[(0,true)]] = some true := by decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Controls
