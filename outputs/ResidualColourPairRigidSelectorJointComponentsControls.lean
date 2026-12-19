import ResidualColourPairRigidSelectorJointComponents
import ResidualColourPairRigidSelectorBinaryPacketsControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

namespace Worker
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scopes scaffold rowSupport localState scope_tag solveDirect solve_direct_total_of_local_bound)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (solvePreparedPackets solveSmall)
end Worker

private def equation (i : Nat) : AffineEquation Nat := ⟨[3*i,3*i+1,3*i+2],true⟩

private def ordinaryAt (i : Nat) : CNF Nat :=
  [[(3*i,true),(3*i+1,true)],[(3*i,false),(3*i+2,true)],[(3*i+1,false),(3*i+2,false)]]

private def family (n : Nat) (extra : CNF Nat) : Mixed :=
  ((List.range n).map equation,extra ++ (List.range n).flatMap ordinaryAt)

private def ordinaryTag (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∀ a ∈ r, ∀ b ∈ r, a.1 / 3 = b.1 / 3

private theorem tagEquation {i v : Nat} (used : v ∈ (equation i).vars) : v / 3 = i := by
  simp only [equation,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> omega

private theorem tagOrdinary {i : Nat} {r : Clause Nat} {l : Literal Nat}
    (used : r ∈ ordinaryAt i) (lit : l ∈ r) : l.1 / 3 = i := by
  simp only [ordinaryAt,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rcases List.mem_pair.mp lit with rfl | rfl <;> (dsimp; omega)

private theorem tagScaffold (n : Nat) {extra : CNF Nat} (aligned : ordinaryTag extra) :
    ordinaryTag (Worker.scaffold (family n extra)) := by
  intro r used a ha b hb
  change r ∈ (extra ++ (List.range n).flatMap ordinaryAt) ++ ((List.range n).map equation).map Worker.rowSupport at used
  rcases List.mem_append.mp used with ordinary | affine
  · rcases List.mem_append.mp ordinary with supplied | generated
    · exact aligned r supplied a ha b hb
    · obtain ⟨i,_,listed⟩ := List.mem_flatMap.mp generated
      exact (tagOrdinary listed ha).trans (tagOrdinary listed hb).symm
  · obtain ⟨e,listed,rfl⟩ := List.mem_map.mp affine
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
    obtain ⟨u,hu,ha'⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,hb'⟩ := List.mem_map.mp hb
    have eqA : u = a.1 := congrArg Prod.fst ha'
    have eqB : v = b.1 := congrArg Prod.fst hb'
    rw [← eqA,← eqB]
    exact (tagEquation hu).trans (tagEquation hv).symm

private theorem eq_injective : Function.Injective equation := by
  intro i j same
  have heads := congrArg (fun e : AffineEquation Nat => e.vars.headD 0) same
  change 3*i = 3*j at heads
  omega

private theorem family_local_rank (n : Nat) {extra : CNF Nat} (aligned : ordinaryTag extra)
    {ns : List Nat} (active : ns ∈ Worker.scopes (family n extra)) :
    (Worker.localState (family n extra) ns).1.length ≤ 1 := by
  obtain ⟨i,_,sameTag⟩ := Worker.scope_tag (fun v => v / 3) (tagScaffold n aligned) active
  have subset : (Worker.localState (family n extra) ns).1 ⊆ [equation i] := by
    intro e used
    obtain ⟨src,overlap⟩ := List.mem_filter.mp used
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp src
    obtain ⟨v,hv,inside⟩ := List.any_eq_true.mp overlap
    have atSame := (sameTag v (List.contains_iff_mem.mp inside)).symm.trans (tagEquation hv)
    exact List.mem_singleton.mpr (congrArg equation atSame.symm)
  have unique : (Worker.localState (family n extra) ns).1.Nodup :=
    (List.nodup_range.map eq_injective).filter _
  exact unique.length_le_of_subset subset

theorem family_decided (n : Nat) {extra : CNF Nat} (aligned : ordinaryTag extra)
    (thin : ∀ r ∈ extra,r.length ≤ 2) : (Worker.solveDirect 1 (family n extra)).isSome = true := by
  apply Worker.solve_direct_total_of_local_bound (fun _ active => family_local_rank n aligned active)
  intro r used
  rcases List.mem_append.mp used with supplied | generated
  · exact thin r supplied
  · obtain ⟨i,_,listed⟩ := List.mem_flatMap.mp generated
    simp only [ordinaryAt,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl <;> simp

private theorem family_scope_large {n : Nat} :
    3*n ≤ (XORSAT.labels (family n []).1).length := by
  have subset : List.range (3*n) ⊆ XORSAT.labels (family n []).1 := by
    intro v listed
    have upper := List.mem_range.mp listed
    have small : v / 3 < n := by omega
    have row : equation (v / 3) ∈ (family n []).1 := List.mem_map_of_mem (List.mem_range.mpr small)
    refine XORSAT.mem_labels.mpr ⟨equation (v / 3),row,?_⟩
    change v ∈ [3*(v/3),3*(v/3)+1,3*(v/3)+2]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simpa only [List.length_range] using (List.nodup_range.length_le_of_subset subset)

theorem global_prepared_budget_declines {n : Nat} (large : 3 ≤ n) :
    Worker.solvePreparedPackets 2 (family n []) = none := by
  have cap : ¬ (XORSAT.labels (family n []).1).length ≤ 6 := by
    have lower := family_scope_large (n := n)
    omega
  have fast : Worker.solveSmall 6 (family n []) = none := by
    simp [Worker.solveSmall,cap]
  rw [Worker.solvePreparedPackets,fast,Option.orElse_none]
  cases result : AffineRelativeBasis.solveBudget 2 (family n []) with
  | none => rfl
  | some b =>
    have fit := (AffineRelativeBasis.solveBudget_domain 2 (family n [])).mp (by simp [result])
    have rows : n ≤ 2 := by simpa [family] using fit.1
    omega

private def mark (v : Nat) : Bool := v % 3 == 1

private theorem family_sat (n : Nat) (extra : CNF Nat) (verified : extra.eval mark = true) :
    Satisfiable (family n extra) := by
  refine ⟨mark,?_,?_⟩
  · intro e used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    have x : mark (3*i) = false := by simp [mark,show (3*i) % 3 = 0 by omega]
    have y : mark (3*i+1) = true := by simp [mark,show (3*i+1) % 3 = 1 by omega]
    have z : mark (3*i+2) = false := by simp [mark,show (3*i+2) % 3 = 2 by omega]
    change mark (3*i) + (mark (3*i+1) + (mark (3*i+2) + 0)) = true
    rw [x,y,z]
    decide
  · have all : CNF.eval mark ((List.range n).flatMap ordinaryAt) = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨i,_,part⟩ := List.mem_flatMap.mp used
      have x : mark (3*i) = false := by simp [mark,show (3*i) % 3 = 0 by omega]
      have y : mark (3*i+1) = true := by simp [mark,show (3*i+1) % 3 = 1 by omega]
      have z : mark (3*i+2) = false := by simp [mark,show (3*i+2) % 3 = 2 by omega]
      simp only [ordinaryAt,List.mem_cons,List.not_mem_nil,or_false] at part
      rcases part with rfl | rfl | rfl <;> simp [Literal.eval,Clause.eval_cons,x,y,z]
    change (extra ++ (List.range n).flatMap ordinaryAt).eval mark = true
    simp [CNF.eval_append,verified,all]

theorem disjoint_sat (n : Nat) : Satisfiable (family n []) := family_sat _ _ rfl

private def bridge : CNF Nat := [[(1,true),(4,true)],[(4,true),(7,true)]]

theorem bridged_sat : Satisfiable (family 3 bridge) := family_sat _ _ (by decide)

theorem pinned_unsat : ¬ Satisfiable (family 3 [[(0,true)]]) := by
  rintro ⟨a,aff,frame⟩
  have clauses := (CNF.eval_eq_true_iff ..).mp frame
  have gate (r : Clause Nat) (used : r ∈ ordinaryAt 0) : r.eval a = true :=
    clauses r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨0,by decide,used⟩))
  have pin := clauses [(0,true)] (List.mem_append_left _ List.mem_cons_self)
  have x : a 0 = true := by simpa [Literal.eval,Clause.eval_cons] using pin
  have wantZ := gate [(0,false),(2,true)] (by simp [ordinaryAt])
  have z : a 2 = true := by simpa [Literal.eval,Clause.eval_cons,x] using wantZ
  have wantY := gate [(1,false),(2,false)] (by simp [ordinaryAt])
  have y : a 1 = false := by simpa [Literal.eval,Clause.eval_cons,z] using wantY
  have odd := aff (equation 0) (List.mem_map_of_mem (by decide : 0 ∈ List.range 3))
  change a 0 + (a 1 + (a 2 + 0)) = true at odd
  rw [x,y,z] at odd
  exact Bool.noConfusion odd

/-- info: ([1, 1, 1], [3]) -/
#guard_msgs in
#eval ((Worker.scopes (family 3 [])).map (fun ns => (Worker.localState (family 3 []) ns).1.length),
  (Worker.scopes (family 3 bridge)).map (fun ns => (Worker.localState (family 3 bridge) ns).1.length))

/-- info: [none, some true, some false, none, some false, some false] -/
#guard_msgs in
#eval [Worker.solvePreparedPackets 2 (family 3 []),
  ComponentPorts.attempt (family 3 []),
  ComponentPorts.attempt (family 3 [[(0,true)]]),
  Worker.solveDirect 2 (family 3 bridge),
  Worker.solveDirect 2 (family 4 ([(9,true)] :: bridge)),
  Worker.solveDirect 2 ([⟨[],true⟩],[])]

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves BinaryPackets.Controls.cyclic_entry_regression.1,
    attempt_preserves BinaryPackets.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.Controls
