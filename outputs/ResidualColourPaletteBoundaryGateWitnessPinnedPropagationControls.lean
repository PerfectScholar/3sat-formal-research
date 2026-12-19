import ResidualColourPaletteBoundaryGateWitnessPinnedPropagationNative
import ResidualColourPaletteBoundaryGateWitnessSynchronizedExchangeControls

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)
open Synchronized.Controls (lit)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

private abbrev negRows := Synchronized.Controls.rows
private abbrev negBase := Synchronized.Controls.board true
private abbrev negBg := Synchronized.Controls.background true
private abbrev negQuery := Synchronized.Controls.query true

def expected : CNF Nat := [[lit 1,lit 2],[lit 4,lit 5],[lit 7,lit 8]]

theorem previous_fixed :
    Synchronized.stage negBg (prepare (negBg.2,negRows),negRows) = negRows :=
  Synchronized.Controls.extra_edge_stationary

theorem initial_forces_only_blocker :
    units (visible (seed ((build negBase,negRows),lit 0),negRows)) = [lit 3] := by decide +kernel

theorem next_forces_clash :
    (visible (sweep (build negBase,negRows) (seed ((build negBase,negRows),lit 0)),negRows)).contains [] = true := by
  decide +kernel

theorem three_refuted :
    dead (reports (build negBase,negRows)) = [lit 0,lit 3,lit 6] := by decide +kernel

theorem one_prune_binary :
    stage negBg (prepare (negBg.2,negRows),negRows) = expected := by
  have removed : prune (reports (build negBase,negRows),negRows) = expected := by
    unfold prune keepIfLive
    rw [three_refuted]
    decide
  have exactNotEmpty : dead (reports (negBg.2,negRows)) ≠ [] := by
    change dead (reports (build negBase,negRows)) ≠ []
    rw [three_refuted]
    decide
  simp only [stage,previous_fixed,beq_self_eq_true,ite_true,List.isEmpty_iff,exactNotEmpty,ite_false]
  change prune (reports (build negBase,negRows),negRows) = expected
  exact removed

theorem previous_raw_also_available :
    (Synchronized.tryClosure (Synchronized.Controls.rawFrame true)).isSome = true := by decide +kernel

theorem binary_new :
    (tryClosure (Synchronized.Controls.rawFrame true)).isSome = true := by decide +kernel

theorem raw_entry : run (Synchronized.Controls.raw true) = some true := by
  obtain ⟨ans,got⟩ := Option.isSome_iff_exists.mp binary_new
  have open_ : (WitnessSplit.prepare (Synchronized.Controls.raw true)).1 = false := by decide +kernel
  have result : run (Synchronized.Controls.raw true) = some ans := by
    have hit : tryClosure (Exchange.attach (Latent.openFrame
        (Roots.preparedScope (WitnessSplit.prepare (Synchronized.Controls.raw true))))) = some ans := got
    simp [run,attempt,open_,solve,hit]
  have satisfiable : (Synchronized.Controls.raw true).Satisfiable :=
    ⟨fun v => v == 1 || v == 4 || v == 8,by decide⟩
  have yes := (run_exact result).mpr satisfiable
  rwa [yes] at result

def supportBase : CNF Nat :=
  [[(0,false),(3,false)],[(0,false),(4,false)],[(0,false),(6,false)],[(1,false),(5,false)],
   [(1,false),(8,false)],[(2,false),(5,false)],[(2,false),(6,false)],[(2,false),(7,false)],
   [(3,false),(4,false)],[(3,false),(8,false)],[(4,false),(7,false)],[(5,false),(6,false)],
   [(5,false),(8,false)],[(7,false),(8,false)]]
def supportRows : CNF Nat := Synchronized.Controls.rows
def support := (build supportBase,supportRows)
def supportedMove : Move := (((lit 1,lit 0),[lit 5,lit 8]),((lit 3,lit 5),[lit 0,lit 4]))
def supportQuery : Background × CNF Nat := ((supportBase,build supportBase),supportRows)

theorem supported_seed_valid :
    ∃ a,(supportBase ++ supportRows).eval a = true ∧ a 0 = true ∧ a 5 = true :=
  ⟨fun n => n == 0 || n == 5 || n == 7,by decide⟩

theorem supported_seed_forces :
    inspect (support,lit 0) = (false,[lit 0,lit 5,lit 7]) := by
  decide +kernel

theorem supported_previous_fixed :
    Synchronized.stage supportQuery.1 (prepare support,supportRows) = supportRows := by decide +kernel

theorem supported_no_dead : dead (reports support) = [] := by decide +kernel

theorem supported_old_gate_false : Synchronized.gate support.1 supportedMove = false := by
  decide +kernel

theorem supported_new_gate_true : gate (support.1,reports support) supportedMove = true := by
  decide +kernel

theorem supported_choice :
    choose (support.1,reports support,prepare support) = some supportedMove := by
  apply beq_iff_eq.mp
  decide +kernel

theorem supported_cut_preserves :
    (supportBase ++ TwoWay.cut supportRows (lit 0)).Satisfiable ↔
      (supportBase ++ supportRows).Satisfiable := by
  have thin : Binary supportBase := by
    intro r hr
    have h : supportBase.all (fun c => Decidable.decide (c.length ≤ 2)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h _ hr)
  exact chosen_cut_exact (b := supportBase) (rs := supportRows) (cs := prepare support) (p := supportedMove)
    thin (prepare_correct _ _) supported_choice

theorem supported_reaches_binary :
    execute supportQuery = [[lit 1,lit 2],[lit 3,lit 4],[lit 6,lit 8]] := by decide +kernel

def square : CNF Nat :=
  [[lit 0,lit 3,lit 4],[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)]]

theorem square_plateau : inspect (((build ([] : CNF Nat)),square),lit 0) = (false,[]) := by
  decide +kernel

theorem square_pivot_impossible : ImpossibleUnder [] square (lit 0) := by
  intro a _ full on
  have a0 : a 0 = true := on
  simp only [square,CNF.eval_cons,Clause.eval_cons,CNF.eval_nil,Clause.eval_nil,lit,Literal.eval] at full
  cases h1 : a 1 <;> cases h2 : a 2 <;> simp [a0,h1,h2] at full

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.Controls
