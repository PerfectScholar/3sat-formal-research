import ResidualCyclicWindowAffineDirectedCapacityRecoverySolver
import ResidualCyclicWindowAffineDirectedCapacityBranchControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn Equations)
open CapacityBranch.Controls (guarded denied guarded_four_denied_impossible)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def addRow (p e : Eqn) : Eqn := ⟨p.vars ++ e.vars,p.rhs + e.rhs⟩

def mixRows : Equations → Equations
  | [] => []
  | head :: tail => head :: tail.map (addRow head)

private theorem add_row_exact {p e : Eqn} {a : Nat → Bool} (hp : p.Holds a) :
    (addRow p e).Holds a ↔ e.Holds a := by
  change (p.vars.map a).sum = p.rhs at hp
  change ((p.vars ++ e.vars).map a).sum = p.rhs + e.rhs ↔ (e.vars.map a).sum = e.rhs
  rw [List.map_append,List.sum_append,hp]
  exact add_left_cancel_iff

theorem mix_rows_exact (rows : Equations) (a : Nat → Bool) :
    (mixRows rows).Holds a ↔ rows.Holds a := by
  cases rows with
  | nil => rfl
  | cons e rest =>
    simp only [mixRows,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_map]
    constructor
    · rintro ⟨first,others⟩
      exact ⟨first,fun r hr => (add_row_exact first).mp (others r hr)⟩
    · rintro ⟨first,others⟩
      exact ⟨first,fun r hr => (add_row_exact first).mpr (others r hr)⟩

def mixed (n : Nat) : State := (mixRows (guarded n).1,(guarded n).2)

theorem mixed_four_denied_impossible :
    ¬ ∃ a,(mixed 4).1.Holds a ∧ (mixed 4).2.eval a = true ∧ denied.eval a = false := by
  rintro ⟨a,rows,body,off⟩
  exact guarded_four_denied_impossible ⟨a,(mix_rows_exact _ _).mp rows,body,off⟩

def matched (extra : Bool) : State :=
  let s := mixed 3
  ((if extra then [⟨[13,14],false⟩] else []) ++ s.1, [[(13,true)],[(14,false)]] ++ s.2)

def matchedModel (v : Nat) : Bool := [1,5,9,13,20].contains v

theorem matched_denied_sat :
    ∃ a,(matched false).1.Holds a ∧ (matched false).2.eval a = true ∧ denied.eval a = false :=
  ⟨matchedModel,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel,by decide +kernel⟩

theorem matched_extra_impossible : ¬ Satisfiable (matched true) := by
  rintro ⟨a,board,body⟩
  have on : a 13 = true := by
    have row := (CNF.eval_eq_true_iff ..).mp body [(13,true)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using row
  have off : a 14 = false := by
    have row := (CNF.eval_eq_true_iff ..).mp body [(14,false)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using row
  have row := board ⟨[13,14],false⟩ (by decide)
  change ([a 13,a 14] : List Bool).sum = false at row
  rw [on,off] at row
  contradiction

theorem recover_empty_of_zero {s : State} (model : s.1.Holds (fun _ => false)) : recover s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e used
  have odd := (recover_mem.mp used).1.2.2.2.2.1
  have row := recover_sound model e used
  have zero (vs : List Nat) : (vs.map fun _ => false).sum = false := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      change false + (vs.map fun _ => false).sum = false
      rw [ih]
      rfl
  change (e.vars.map fun _ => false).sum = e.rhs at row
  exact Bool.false_ne_true ((zero e.vars).symm.trans (row.trans odd))

theorem cover_requires_tautology_at_zero {s : State} (model : s.1.Holds (fun _ => false)) :
    covers s = true ↔ ∀ a,s.1.Holds a := by
  unfold covers
  rw [recover_empty_of_zero model,SignedCoverStream.implies_exact]
  exact ⟨fun h a => h a (fun _ he => (List.not_mem_nil he).elim),fun h a _ => h a⟩

#print axioms mix_rows_exact
#print axioms mixed_four_denied_impossible
#print axioms matched_denied_sat
#print axioms matched_extra_impossible
#print axioms cover_requires_tautology_at_zero

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Controls
