import ResidualColourPairRigidSelectorPairPeel
import ResidualColourPairRigidSelectorLeafPeelControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.PairPeel.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

namespace Worker
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (solveDirect solve_direct_exact)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair
  (expose expose_sat)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.PairPeel
  (pick step step_exact ready ready_total)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel
  (names)
end Worker

private def equation (i : Nat) : AffineEquation Nat :=
  ⟨[3*i,3*i+1,3*i+2],true⟩

private def ordinary (i : Nat) : CNF Nat :=
  [[(3*i,true),(3*i+1,true)],[(3*i,false),(3*i+2,true)],[(3*i+1,false),(3*i+2,false)]]

private def links (n : Nat) : CNF Nat :=
  (List.range (n-1)).map fun i => [(3*i+1,true),(3*(i+1)+1,true)]

private def bypass (n : Nat) : CNF Nat :=
  (List.range (n-1)).map fun i => [(3*i,false),(3*(i+1),false)]

private def chain (n : Nat) (extra : CNF Nat) : Mixed :=
  ((List.range n).map equation,extra ++ (List.range n).flatMap ordinary ++ links n)

private def marked (v : Nat) : Bool := v % 3 == 1

private theorem core_sat (n : Nat) (extra : CNF Nat) (h : extra.eval marked = true) :
    Satisfiable (chain n extra) := by
  have x (i : Nat) : marked (3*i) = false := by simp [marked,show (3*i) % 3 = 0 by omega]
  have y (i : Nat) : marked (3*i+1) = true := by simp [marked,show (3*i+1) % 3 = 1 by omega]
  have z (i : Nat) : marked (3*i+2) = false := by simp [marked,show (3*i+2) % 3 = 2 by omega]
  refine ⟨marked,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  · intro e used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    change marked (3*i) + (marked (3*i+1) + (marked (3*i+2) + 0)) = true
    rw [x,y,z]
    decide
  · intro r used
    rcases List.mem_append.mp used with initial | crossing
    · rcases List.mem_append.mp initial with outside | internal
      · exact (CNF.eval_eq_true_iff ..).mp h r outside
      · obtain ⟨i,_,old⟩ := List.mem_flatMap.mp internal
        simp only [ordinary,List.mem_cons,List.not_mem_nil,or_false] at old
        rcases old with rfl | rfl | rfl
        · simp [Literal.eval,Clause.eval_cons,x,y]
        · simp [Literal.eval,Clause.eval_cons,x,z]
        · simp [Literal.eval,Clause.eval_cons,y,z]
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp crossing
      simp [Literal.eval,Clause.eval_cons,y]

theorem connected_sat (n : Nat) : Satisfiable (chain n []) := core_sat _ _ rfl

theorem two_contacts_sat : Satisfiable (chain 3 (bypass 3)) := core_sat _ _ (by decide)

theorem pinned_unsat : ¬ Satisfiable (chain 3 ([[(0,true)]] ++ bypass 3)) := by
  rintro ⟨a,aff,frame⟩
  have clauses := (CNF.eval_eq_true_iff ..).mp frame
  have gate (r : Clause Nat) (used : r ∈ ordinary 0) : r.eval a = true :=
    clauses r (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨0,by decide,used⟩)))
  have pin := clauses [(0,true)] (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
  have x : a 0 = true := by simpa [Literal.eval,Clause.eval_cons] using pin
  have wantZ := gate [(0,false),(2,true)] (by simp [ordinary])
  have z : a 2 = true := by simpa [Literal.eval,Clause.eval_cons,x] using wantZ
  have wantY := gate [(1,false),(2,false)] (by simp [ordinary])
  have y : a 1 = false := by simpa [Literal.eval,Clause.eval_cons,z] using wantY
  have odd := aff (equation 0) (List.mem_map_of_mem (by decide : 0 ∈ List.range 3))
  change a 0 + (a 1 + (a 2 + 0)) = true at odd
  rw [x,y,z] at odd
  exact Bool.noConfusion odd


/-- The third set of links makes each neighboring pair of triangles share three disjoint contacts. -/
private def third (n : Nat) : CNF Nat :=
  (List.range (n-1)).map fun i => [(3*i+2,false),(3*(i+1)+2,false)]

theorem three_contacts_sat : Satisfiable (chain 3 (bypass 3 ++ third 3)) :=
  core_sat _ _ (by decide)

private def twoContactControl (extra : CNF Nat) : Mixed := chain 3 (extra ++ bypass 3)

private def firstResidual (s : Mixed) : Mixed := Worker.step 2 (Worker.expose s)

private theorem verdict_from_ready {s : Mixed} {b : Bool}
    (h : Worker.ready 2 (firstResidual s) = true)
    (expected : b = true ↔ Satisfiable s) : Worker.solveDirect 2 (firstResidual s) = some b := by
  obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp (Worker.ready_total h)
  have exactVerdict := (Worker.solve_direct_exact found).trans
    ((Worker.step_exact 2 _).trans (Worker.expose_sat s))
  have same := Bool.eq_iff_iff.mpr (exactVerdict.trans expected.symm)
  simpa only [same] using found

theorem two_contact_verdicts
    (satReady : Worker.ready 2 (firstResidual (twoContactControl [])) = true)
    (unsatReady : Worker.ready 2 (firstResidual (twoContactControl [[(0,true)]])) = true) :
    Worker.solveDirect 2 (firstResidual (twoContactControl [])) = some true ∧
      Worker.solveDirect 2 (firstResidual (twoContactControl [[(0,true)]])) = some false :=
  ⟨verdict_from_ready satReady (iff_of_true rfl two_contacts_sat),
    verdict_from_ready unsatReady (iff_of_false Bool.false_ne_true pinned_unsat)⟩

/-- info: (9, 8, 2, true, true) -/
#guard_msgs in
#eval
  let initial := Worker.expose (twoContactControl [])
  let first := firstResidual (twoContactControl [])
  ((Worker.names initial).length, (Worker.names first).length, first.1.length,
    Worker.ready 2 first, Worker.ready 2 (firstResidual (twoContactControl [[(0,true)]])))

/-- info: true -/
#guard_msgs in
#eval (Worker.pick 2 (Worker.expose (chain 3 (bypass 3 ++ third 3)))).isNone

/-- info: [some true, some false] -/
#guard_msgs in
#eval [PairPorts.attempt 2 (chain 1 []),PairPorts.attempt 2 (chain 1 [[(0,true)]])]

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves LeafPeel.Controls.cyclic_entry_regression.1,
    attempt_preserves LeafPeel.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.PairPeel.Controls

