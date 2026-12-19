import ResidualAffineCoverTwoCutsRaw
import ResidualAffineCoverTwoCutsSharing
import ResidualAffineCoverGroupedSaturationControls

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open AffineCoverLeaf (Query)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift)

set_option maxRecDepth 15200
set_option maxHeartbeats 13500000

private abbrev compiled := AffineCoverGuard.Restriction.ScopePair.Shared.compile

def fanoQuery : Query := compiled (shift NAE.fano)
def changed : CNF Nat := NAE.fano.set 13 [(3,false),(5,false),(6,true)]
def changedQuery : Query := compiled (shift changed)
def first : Eqn := ⟨[2,3],false⟩
def sameEdge : Eqn := ⟨[2,4],false⟩
def otherEdge : Eqn := ⟨[2,5],false⟩

def values (e : Eqn) : List Eqn := [e,AffineWidthTwo.negate e]

def cells (e f : Eqn) : List (Eqn × Eqn) :=
  (values e).flatMap fun x => (values f).map fun y => (x,y)

theorem one_literal_changes_at_fixed_scopes :
    NAE.fano.map (List.map Prod.fst) = changed.map (List.map Prod.fst) ∧
      ((NAE.fano.flatten.zip changed.flatten).filter (fun (a,b) => a.2 != b.2)).length = 1 := by
  decide +kernel

theorem chosen_keys_in_both_pools :
    first ∈ directions fanoQuery ∧ otherEdge ∈ directions fanoQuery ∧
    first ∈ directions changedQuery ∧ otherEdge ∈ directions changedQuery := by
  decide +kernel

theorem chosen_single_directions_leave_both_signs_open :
    (values first).map (fun e => ask (cut fanoQuery e)) = [none,none] ∧
    (values otherEdge).map (fun e => ask (cut fanoQuery e)) = [none,none] := by
  decide +kernel

theorem one_edge_refutes_its_own_cell_only :
    ((cells first sameEdge).map fun (e,f) => ask (cell fanoQuery e f)) = [some false,none,none,none] ∧
      ((cells first sameEdge).map fun (e,f) => repeats fanoQuery e f) = [true,false,false,false] := by
  decide +kernel

theorem distinct_edges_produce_four_live_noncopy_cells :
    (cells first otherEdge).all (fun (e,f) => XORSAT.solve (cell fanoQuery e f).1 && !repeats fanoQuery e f)
      = true := by
  decide +kernel

theorem crossed_pair_changes_the_verdict :
    probe fanoQuery first otherEdge = some false ∧ probe changedQuery first otherEdge = some true := by
  decide +kernel

theorem all_four_crossed_cells_refuted :
    (cells first otherEdge).map (fun (e,f) => ask (cell fanoQuery e f)) =
      [some false,some false,some false,some false] := by
  have independentHere : independent (stage fanoQuery first) otherEdge = true := by decide +kernel
  have hit := crossed_pair_changes_the_verdict.1
  rw [probe_unshared fanoQuery first otherEdge independentHere] at hit
  obtain ⟨pos,neg⟩ := (join_false ..).mp hit
  obtain ⟨posPos,posNeg⟩ := (join_false ..).mp pos
  obtain ⟨negPos,negNeg⟩ := (join_false ..).mp neg
  simp [cells,values,posPos,posNeg,negPos,negNeg]

private theorem run_at_fixed {q : Query} {e f : Eqn}
    (fixed : AffineCoverGrouped.Saturation.close q = q) (live : q.2.isEmpty = false)
    (he : e ∈ directions q) (hf : f ∈ directions q)
    {bit : Bool} (hit : probe q e f = some bit) : run q = some bit := by
  simpa [run,fixed,fallback,AffineCoverPairClosure.finish,live] using scan_keeps_any_pair he hf hit

theorem raw_same_scope_controls_answer_differently :
    runCNF NAE.fano = some false ∧ runCNF changed = some true := by
  have fanoFixed : AffineCoverGrouped.Saturation.close fanoQuery = fanoQuery := by
    have stopped : AffineCoverGrouped.Saturation.Stopped fanoQuery :=
      AffineCoverGrouped.Saturation.Controls.fano_still_has_no_first_move
    have fixed : AffineCoverGrouped.Saturation.step fanoQuery = fanoQuery := by
      simp [AffineCoverGrouped.Saturation.step,(AffineCoverGrouped.Saturation.ordinary_off _).mpr stopped.1,stopped.2]
    exact Function.iterate_fixed fixed _
  have changedFixed : AffineCoverGrouped.Saturation.close changedQuery = changedQuery := by
    decide +kernel
  have readyFano : EUThreeSAT.syntaxCheck NAE.fano = true := by decide +kernel
  have readyChanged : EUThreeSAT.syntaxCheck changed = true := by decide +kernel
  have pendingFano : fanoQuery.2.isEmpty = false := by decide +kernel
  have pendingChanged : changedQuery.2.isEmpty = false := by decide +kernel
  obtain ⟨e,f,e',f'⟩ := chosen_keys_in_both_pools
  change (if EUThreeSAT.syntaxCheck NAE.fano then run fanoQuery else none) = some false ∧
    (if EUThreeSAT.syntaxCheck changed then run changedQuery else none) = some true
  rw [ite_eq_left readyFano,ite_eq_left readyChanged]
  exact ⟨run_at_fixed fanoFixed pendingFano e f crossed_pair_changes_the_verdict.1,
    run_at_fixed changedFixed pendingChanged e' f' crossed_pair_changes_the_verdict.2⟩

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Controls

