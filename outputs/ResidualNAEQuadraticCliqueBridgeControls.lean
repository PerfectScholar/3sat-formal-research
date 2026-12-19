import ResidualNAEQuadraticCliqueBridgeEntry
import ResidualNAEQuadraticCliqueGaugeControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge.Controls

open Cslib.Logic.PL
open Iteration (evalInteger)

set_option maxHeartbeats 12000000
set_option maxRecDepth 43000

private def shiftNames (n : Nat) (f : CNF Nat) : CNF Nat := f.map (List.map (fun l => (l.1+n,l.2)))

private def pairRows (u v spare : Nat) : CNF Nat :=
  let a : Clause Nat := [(u,true),(v,true),(spare,true)]
  let b : Clause Nat := [(u,true),(v,true),(spare,false)]
  [a,a.map flipLiteral,b,b.map flipLiteral]

private def join (f : CNF Nat) : CNF Nat := f ++ shiftNames 100 Gauge.Controls.attractive ++ pairRows 0 100 200
private def sat : CNF Nat := join Gauge.Controls.sat
private def unsat : CNF Nat := join Gauge.Controls.unsat

private def report (f : CNF Nat) := (compile f).map (fun e =>
  let plan := strip (Budget.normalize e)
  (f.length,e.1,(removed (Budget.normalize e).2),plan.1,ComponentMinimum.fast f.length e,fast f.length e))

#eval (report sat,report unsat)

theorem old_bridge_control_decided :
    (compile sat).bind (ComponentMinimum.fast sat.length) = none ∧
      (compile unsat).bind (ComponentMinimum.fast unsat.length) = none ∧
      (compile sat).bind (fast sat.length) = some true ∧
      (compile unsat).bind (fast unsat.length) = some false := by
  decide +kernel

theorem raw_shift_recovers_thresholds :
    (compile sat).map (fun e => (strip (Budget.normalize e)).1) = some (-34) ∧
      (compile unsat).map (fun e => (strip (Budget.normalize e)).1) = some (-42) := by
  decide +kernel

private def left : List Coupling := [((0,1),4),((0,2),16),((1,2),16)]
private def right : List Coupling := uniform [3,4,5] (-2)

private def links (aligned : Bool) : List Coupling := [((0,3),2),((1,3),if aligned then 2 else -2)]
private def twoPorts (aligned : Bool) : List Coupling := left ++ right ++ links aligned

private theorem append_cost (xs ys : List Coupling) (a : Nat → Bool) :
    evalInteger (xs ++ ys) a = evalInteger xs a + evalInteger ys a := by
  simp [evalInteger,List.map_append,List.sum_append]

private theorem left_floor (a : Nat → Bool) : -28 ≤ evalInteger left a := by
  cases hu : a 0 <;> cases hv : a 1 <;> cases hz : a 2 <;> norm_num [left,evalInteger,intSpin,hu,hv,hz]

private theorem left_different (a : Nat → Bool) (apart : a 0 ≠ a 1) : evalInteger left a = -4 := by
  cases hu : a 0 <;> cases hv : a 1 <;> cases hz : a 2 <;> simp_all [left,evalInteger,intSpin]

theorem aligned_two_port_minimum : ComponentMinimum.IsMinimum (twoPorts true) (-38) := by
  refine ⟨⟨fun x => x == 0 || x == 1,by decide +kernel⟩,?_⟩
  intro a
  have r := Budget.floor_bound a right
  have linksFloor := Budget.floor_bound a (links true)
  have rLower : -6 ≤ evalInteger right a := (show -6 = Budget.floor right by rfl) ▸ r
  have linkLower : -4 ≤ evalInteger (links true) a := (show -4 = Budget.floor (links true) by rfl) ▸ linksFloor
  unfold twoPorts
  rw [append_cost,append_cost]
  nlinarith only [left_floor a,rLower,linkLower]

theorem opposed_two_port_minimum : ComponentMinimum.IsMinimum (twoPorts false) (-34) := by
  refine ⟨⟨fun x => x == 0 || x == 1,by decide +kernel⟩,?_⟩
  intro a
  have r := Budget.floor_bound a right
  have rLower : -6 ≤ evalInteger right a := (show -6 = Budget.floor right by rfl) ▸ r
  unfold twoPorts
  rw [append_cost,append_cost]
  by_cases agree : a 0 = a 1
  · have cancel : evalInteger (links false) a = 0 := by
      by_cases h : a 1 = a 3 <;> simp [links,evalInteger,intSpin,agree,h]
    rw [cancel]
    linarith only [left_floor a,rLower]
  · have floorLinks := Budget.floor_bound a (links false)
    have linkLower : -4 ≤ evalInteger (links false) a := (show -4 = Budget.floor (links false) by rfl) ▸ floorLinks
    rw [left_different a agree]
    linarith only [rLower,linkLower]

theorem neither_link_is_a_bridge :
    removed (twoPorts true) = [] ∧ removed (twoPorts false) = [] := by
  decide +kernel

#print axioms old_bridge_control_decided
#print axioms raw_shift_recovers_thresholds
#print axioms aligned_two_port_minimum
#print axioms opposed_two_port_minimum
#print axioms neither_link_is_a_bridge

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge.Controls
