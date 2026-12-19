import ResidualAffineCoverGroupedSaturationNative
import ResidualAffineCoverGroupedControls

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverGuard.Restriction (rank)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift)

set_option maxRecDepth 15000
set_option maxHeartbeats 8900000

def firstSide : Eqn := ⟨[1],false⟩
def secondSide : Eqn := ⟨[4],false⟩

def first : Denials :=
  [[firstSide,⟨[2],false⟩],[firstSide,⟨[3],false⟩],[firstSide,⟨[2,3],false⟩]]

def second (flipped : Bool) : Denials :=
  let anchor : Eqn := ⟨[1],true⟩
  [[anchor,secondSide,⟨[5],false⟩],[anchor,secondSide,⟨[6],false⟩],
    [anchor,secondSide,⟨[5,6],flipped⟩]]

def cascade (flipped : Bool) : Query := ([],first ++ second flipped)

theorem original_sweep_stalls_on_both :
    AffineCoverGrouped.run (cascade false) = none ∧ AffineCoverGrouped.run (cascade true) = none := by
  decide +kernel

theorem first_group_activates_the_next_group :
    offer (cascade false) = some firstSide ∧ offer (cascade true) = some firstSide ∧
    (step (cascade false)).2 = second false ∧ (step (cascade true)).2 = second true ∧
    offer (step (cascade false)) = some secondSide ∧ offer (step (cascade true)) = none := by
  decide +kernel

theorem second_group_drops_from_rank_three_to_two :
    (second false).all (fun d => rank [] d == 3) = true ∧
    (second true).all (fun d => rank [] d == 3) = true ∧
    (second false).all (fun d => rank (step (cascade false)).1 d == 2) = true ∧
    (second true).all (fun d => rank (step (cascade true)).1 d == 2) = true := by
  decide +kernel

theorem repeated_closure_solves_only_the_covering_case :
    run (cascade false) = some true ∧ run (cascade true) = none ∧ (close (cascade false)).2 = [] ∧
      (close (cascade true)).2 = second true := by
  decide +kernel

theorem changed_case_retains_a_model : AffineCoverLeaf.SAT (cascade true) := by
  refine ⟨fun v => (v == 1) || (v == 5) || (v == 6),?_⟩
  simp [cascade,first,second,firstSide,secondSide,AffineSystem.Holds,AffineEquation.Holds,
    Bool.add_eq_xor,Bool.zero_eq_false]

private abbrev fanoQuery : Query :=
  AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift NAE.fano)

theorem fano_still_has_no_first_move : Stopped fanoQuery := by
  have grouped : equations fanoQuery = [] := AffineCoverGrouped.Controls.fano_grouping_has_no_move.2.1
  have same : AffineCoverPairClosure.close fanoQuery = fanoQuery :=
    AffineCoverGrouped.Controls.fano_grouping_has_no_move.1
  have ordinaryStop := AffineCoverPairClosure.close_stops fanoQuery
  rw [same] at ordinaryStop
  refine ⟨ordinaryStop,?_⟩
  cases hit : offer fanoQuery with
  | none => rfl
  | some e =>
    have existsRow := equations_complete (offer_sound hit).1 (offer_sound hit).2
    obtain ⟨r,used,_⟩ := existsRow
    rw [grouped] at used
    exact (List.not_mem_nil used).elim

theorem fano_unchanged_after_saturation : runCNF NAE.fano = none ∧ ¬ NAE.fano.Satisfiable := by
  have old := AffineCoverGrouped.Controls.fano_still_unresolved
  have done : step fanoQuery = fanoQuery := by
    simp [step,(ordinary_off _).mpr fano_still_has_no_first_move.1,fano_still_has_no_first_move.2]
  have same : close fanoQuery = fanoQuery := Function.iterate_fixed done _
  have nonempty : fanoQuery.2.isEmpty = false := by decide +kernel
  have typed : EUThreeSAT.syntaxCheck NAE.fano = true := by decide +kernel
  change (if EUThreeSAT.syntaxCheck NAE.fano then run fanoQuery else none) = none ∧ _
  exact ⟨by simp [typed,run,AffineCoverPairClosure.finish,same,nonempty],old.2⟩

end CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation.Controls

