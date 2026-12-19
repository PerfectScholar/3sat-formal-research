import ResidualOrdinarySettledBackdoorNative
import ResidualOrdinaryBalancedBackdoorCapacity

namespace CanonicalResidual.OrdinarySettledBackdoor

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open OrdinaryBalancedBackdoor (Packet packet size separate leaf)
open OrdinaryBalancedPairBackdoor (pairs planBoards share_covers)
open ParityElimination.WidthTwo.IsolatedTriangles (settleSource solveSettled)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections (boards meet sectionResult)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor (supports)

set_option maxRecDepth 32000
set_option maxHeartbeats 58000000

private def escape : Formula := [[(2,false),(11,true),(6,false)],
   [(10,true),(1,true),(8,true)],
   [(9,true),(4,false),(3,true)],
   [(5,true),(0,true),(7,true)],
   [(10,false),(1,false),(2,true)],
   [(8,false),(6,true),(7,true)],
   [(5,true),(3,false),(11,true)],
   [(4,true),(9,true),(0,false)],
   [(8,true),(6,true),(1,true)],
   [(5,false),(10,true),(9,false)],
   [(2,true),(0,true),(7,false)],
   [(11,false),(3,true),(4,true)]]

private def cube : Formula :=
  [[0,4,8],[1,5,8],[2,4,9],[3,5,9],[0,6,10],[1,7,10],[2,6,11],[3,7,11]].map
    (fun row => row.map (·,true))

private def clash : Formula := [[(0,true)],[(0,false)]]

private theorem escape_closed : settleSource escape = escape := by decide +kernel

private theorem escape_packet : separate escape = some [packet escape] := by decide +kernel

private theorem escape_count : escape.distinctVars.length = 12 := by decide +kernel

private theorem escape_no_leaf : leaf (packet escape) = none := by
  have each : ∀ v ∈ escape.distinctVars, OrdinaryBalancedBackdoor.incidence (supports escape) v ≤ 3 := by
    decide +kernel
  apply OrdinaryBalancedBackdoor.leaf_refuses_by_degree (degree := 3)
  · intro v
    by_cases live : v ∈ escape.distinctVars
    · exact each v live
    · rw [OrdinaryBalancedBackdoor.incidence_zero_of_absent live]
      decide
  · decide +kernel

private theorem escape_no_single : OrdinaryBalancedBackdoor.choose (packet escape) = none := by decide +kernel

private theorem raw_large_branch_table : ∀ e ∈ pairs escape.distinctVars,
    ((boards (OrdinaryBalancedPairBackdoor.secondSide (packet escape) e.1 e.2 false false)).any
      (fun b => decide (6 < size b))) = true := by decide +kernel

theorem escape_no_raw_pair : OrdinaryBalancedPairBackdoor.choosePair (packet escape) = none := by
  cases h : OrdinaryBalancedPairBackdoor.choosePair (packet escape) with
  | none => rfl
  | some e =>
    have listed : e ∈ pairs escape.distinctVars := List.mem_of_find?_eq_some h
    obtain ⟨b,used,large⟩ := List.any_eq_true.mp (raw_large_branch_table e listed)
    have grouped : b ∈ planBoards (OrdinaryBalancedPairBackdoor.twoPlan (packet escape) e) :=
      List.mem_append_left _ (share_covers.mpr (.inl used))
    have half := (OrdinaryBalancedPairBackdoor.choosePair_spec h).2.2.2 b grouped
    have lower : 6 < size b := of_decide_eq_true large
    have n : size (packet escape) = 12 := escape_count
    omega

private theorem escape_old_none : OrdinaryBalancedPairBackdoor.run escape = none := by
  have noPlan : OrdinaryBalancedPairBackdoor.choosePlan (packet escape) = none := by
    simp [OrdinaryBalancedPairBackdoor.choosePlan,escape_no_single,escape_no_raw_pair]
  rw [OrdinaryBalancedPairBackdoor.run_spec,escape_packet,escape_count]
  change meet (some true) (OrdinaryBalancedPairBackdoor.spec (12+1) (packet escape)) = none
  simp only [OrdinaryBalancedPairBackdoor.spec,escape_no_leaf,Option.orElse_none,noPlan,Option.elim_none]
  rfl

theorem restriction_enables_closure :
    settleSource escape = escape ∧ solveSettled escape = none ∧ OrdinaryBalancedPairBackdoor.run escape = none ∧
      chooseOne (packet escape) = some 2 ∧
      ((boards (OrdinaryBalancedBackdoor.restrictSection (packet escape) 2 false)).map size) = [11] ∧
      ((boards (OrdinaryBalancedBackdoor.restrictSection (packet escape) 2 true)).map size) = [11] ∧
      settleSource (escape.restrict 2 false) = [] ∧ settleSource (escape.restrict 2 true) = [] := by
  exact ⟨escape_closed,by rw [solveSettled,escape_closed]; decide +kernel,escape_old_none,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

theorem settled_cut_recovers_sat : run escape = some true ∧ escape.Satisfiable := by
  have hit : run escape = some true := by decide +kernel
  exact ⟨hit,(run_exact hit).mp rfl⟩

theorem cube_closes_before_cut : settleSource cube = [] ∧ run cube = some true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem settled_cut_preserves_unsat : run clash = some false ∧ ¬ clash.Satisfiable := by
  have hit : run clash = some false := by decide +kernel
  exact ⟨hit,fun sat => Bool.false_ne_true ((run_exact hit).mpr sat)⟩

#eval (solveSettled escape,OrdinaryBalancedPairBackdoor.run escape,chooseOne (packet escape),
  run escape,run cube,run clash)

#print axioms escape_no_raw_pair
#print axioms restriction_enables_closure
#print axioms settled_cut_recovers_sat
#print axioms cube_closes_before_cut
#print axioms settled_cut_preserves_unsat

end CanonicalResidual.OrdinarySettledBackdoor
