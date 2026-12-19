import ResidualOrdinaryBalancedPairBackdoorNative
import ResidualOrdinaryBalancedBackdoorControls

namespace CanonicalResidual.OrdinaryBalancedPairBackdoor

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open OrdinaryBalancedBackdoor (Packet packet size restrictSection)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections (Section boards meet sectionResult)

set_option maxRecDepth 32000
set_option maxHeartbeats 58000000

private def shape (cycle : Bool) : Formula :=
  (List.range 8).map (fun i => [(i,false),((if cycle then (i+1)%8 else i+1),true),(9+i,true)])

private def ring := shape true
private def line := shape false

private def cube : Formula :=
  [[0,4,8],[1,5,8],[2,4,9],[3,5,9],[0,6,10],[1,7,10],[2,6,11],[3,7,11]].map
    (fun row => row.map (·,true))

private def obstruction : Formula :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => [(0,a),(1,b),(2,c)]

private def counts (f : Formula) (u v : Nat) (bit : Bool) : Nat × Nat :=
  let p := packet f
  ((boards (secondSide p u v bit false)).length + (boards (secondSide p u v bit true)).length,
    (pairBoards (pairAt p u v bit)).length)

theorem ring_pair_recovers_sat :
    OrdinaryBalancedBackdoor.leaf (packet ring) = none ∧
    OrdinaryBalancedBackdoor.choose (packet ring) = none ∧
    OrdinaryBalancedBackdoor.run ring = none ∧
    choosePair (packet ring) = some (0,4) ∧ run ring = some true ∧ ring.Satisfiable := by
  obtain ⟨leaf,old,undecided,sat⟩ := OrdinaryBalancedBackdoor.cycle_remains_uncovered
  exact ⟨leaf,old,undecided,by decide +kernel,by decide +kernel,sat⟩

theorem path_pair_shares_two_components :
    counts line 1 10 false = (4,2) ∧
      (pairFit (pairAt (packet line) 1 10 false) ↔ (line.restrict 1 false).Satisfiable) := by
  refine ⟨by decide +kernel,?_⟩
  exact (share_exact ..).trans
    ((or_congr (OrdinaryBalancedBackdoor.section_exact _) (OrdinaryBalancedBackdoor.section_exact _)).trans
      (CNF.satisfiable_iff_restrict _ 10).symm)

private theorem share_keeps_left {a b : Section} {p : Packet} (member : p ∈ boards a) :
    p ∈ pairBoards (share a b) := by
  cases a with
  | none => simp [boards] at member
  | some xs =>
    cases b with
    | none => exact member
    | some ys =>
      by_cases h : ys.contains p = true
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨member,h⟩))
      · have h' : (!ys.contains p) = true := congrArg Bool.not (Bool.eq_false_of_not_eq_true h)
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨member,h'⟩))

private theorem cube_first_leaf : OrdinaryBalancedBackdoor.leaf (packet cube) = none := by
  open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor (supports) in
  have each : ∀ v ∈ cube.distinctVars, OrdinaryBalancedBackdoor.incidence (supports cube) v ≤ 2 := by decide +kernel
  apply OrdinaryBalancedBackdoor.leaf_refuses_by_degree (degree := 2)
  · intro v
    by_cases live : v ∈ cube.distinctVars
    · exact each v live
    · rw [OrdinaryBalancedBackdoor.incidence_zero_of_absent live]
      decide
  · decide +kernel

private theorem cube_no_single : OrdinaryBalancedBackdoor.choose (packet cube) = none := by decide +kernel

private theorem cube_false_branch :
    ∀ e ∈ pairs cube.distinctVars,
      ((boards (secondSide (packet cube) e.1 e.2 false false)).map size) = [10] := by decide +kernel

private theorem cube_no_pair : choosePair (packet cube) = none := by
  cases h : choosePair (packet cube) with
  | none => rfl
  | some e =>
    have listed : e ∈ pairs cube.distinctVars := List.mem_of_find?_eq_some h
    have ten : 10 ∈ (boards (secondSide (packet cube) e.1 e.2 false false)).map size := by
      rw [cube_false_branch e listed]
      exact List.mem_cons_self
    obtain ⟨b,member,hb⟩ := List.mem_map.mp ten
    have inPlan : b ∈ planBoards (twoPlan (packet cube) e) :=
      List.mem_append_left _ (share_keeps_left member)
    have half := (choosePair_spec h).2.2.2 b inPlan
    have cubeSize : size (packet cube) = 12 := by decide +kernel
    omega

theorem cube_two_cuts_still_undecided :
    OrdinaryBalancedBackdoor.leaf (packet cube) = none ∧
    OrdinaryBalancedBackdoor.choose (packet cube) = none ∧ choosePair (packet cube) = none ∧
    run cube = none ∧ cube.Satisfiable := by
  have sections : OrdinaryBalancedBackdoor.separate cube = some [packet cube] := by decide +kernel
  have noPlan : choosePlan (packet cube) = none := by simp [choosePlan,cube_no_single,cube_no_pair]
  have unresolved : run cube = none := by
    rw [run_spec,sections]
    have nameCount : cube.distinctVars.length = 12 := by decide +kernel
    rw [nameCount]
    change meet (some true) (spec (12+1) (packet cube)) = none
    simp only [spec,cube_first_leaf,Option.orElse_none,noPlan,Option.elim_none]
    rfl
  exact ⟨cube_first_leaf,cube_no_single,cube_no_pair,unresolved,⟨fun _ => true,by decide +kernel⟩⟩

theorem negative_verdict_sound : run obstruction = some false ∧ ¬ obstruction.Satisfiable := by
  have h : run obstruction = some false := by decide +kernel
  exact ⟨h,fun sat => Bool.false_ne_true ((run_exact h).mpr sat)⟩

#eval (choosePair (packet ring),run ring,counts line 1 10 false,run cube,run obstruction)

#print axioms ring_pair_recovers_sat
#print axioms path_pair_shares_two_components
#print axioms cube_two_cuts_still_undecided
#print axioms negative_verdict_sound

end CanonicalResidual.OrdinaryBalancedPairBackdoor
