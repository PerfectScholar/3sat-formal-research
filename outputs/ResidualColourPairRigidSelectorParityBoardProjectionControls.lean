import ResidualColourPairRigidSelectorParityBoardProjection
import ResidualColourPairRigidSelectorParityInterfaceControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open PhaseJoin.AffineRows (Eqn Equations)
open PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions translated)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface
  (localCore fragment)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (interface_cap_iff projected_preserves projected_exact)

local notation "projectionInterface" =>
  CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.interface
local notation "localInterface" =>
  CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.interface

private def formula (positive : Bool) : CNF Nat :=
  [[(0,true),(1,true)],[(2,positive),(3,positive)]]

private def shared : XORSAT.System :=
  [⟨[0,2],false⟩,⟨[1,2],false⟩,⟨[2,3],false⟩]

private def coupled (positive : Bool) : Mixed := (shared,formula positive)

private def independent : Mixed := ([⟨[0,2],false⟩,⟨[1,3],false⟩],formula true)

private theorem linked {a : Nat → Bool} {u v : Nat}
    (h : (AffineEquation.mk [u,v] false).Holds a) : a u = a v := by
  change a u + (a v + 0) = false at h
  generalize a u = x at h ⊢
  generalize a v = y at h ⊢
  cases x <;> cases y <;> (first | rfl | exact (Bool.noConfusion h))

private def unit (v : Nat) : Eqn := ⟨[v],false⟩

private def star (n : Nat) : Equations :=
  (List.range n).map fun v => ⟨[v,n],false⟩

private theorem unit_exact (a : Nat → Bool) (v : Nat) : (unit v).Holds a ↔ a v = false := by
  change a v + 0 = false ↔ a v = false
  rw [add_zero]

private theorem without_center (n : Nat) : (List.range n).contains n = false :=
  Bool.eq_false_iff.mpr fun used => Nat.lt_irrefl n (List.mem_range.mp (List.contains_iff_mem.mp used))

private theorem star_units (n : Nat) :
    (star n).map (fragment (List.range n)) = (List.range n).map unit := by
  rw [star,List.map_map]
  apply List.map_congr_left
  intro v hv
  simp only [Function.comp_apply,fragment,unit,List.filter_cons,List.filter_nil,
    List.contains_iff_mem.mpr hv,without_center,ite_true,Bool.false_eq_true,ite_false]

private theorem star_has_no_local_rows (n : Nat) : localCore (star n) (List.range n) = [] := by
  rw [localCore,List.filter_eq_nil_iff]
  intro e used fit
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
  have yes := List.all_eq_true.mp fit n (by simp)
  rw [without_center] at yes
  contradiction

private theorem independent_units (vs : List Nat) (distinct : vs.Nodup) :
    AffineRelativeBasis.select [] (vs.map unit) = vs.reverse.map unit := by
  have run (todo seen : List Nat) (noDup : (todo ++ seen).Nodup) :
      (todo.map unit).foldl (AffineRelativeBasis.step []) (seen.map unit) =
        (todo.reverse ++ seen).map unit := by
    induction todo generalizing seen with
    | nil => rfl
    | cons v rest ih =>
      have absent : v ∉ seen := fun present =>
        (List.nodup_cons.mp noDup).1 (List.mem_append_right _ present)
      let a (w : Nat) := decide (w = v)
      have model : AffineSystem.Holds (seen.map unit ++ []) a := by
        intro e used
        have hit : e ∈ seen.map unit := by simpa only [List.append_nil] using used
        obtain ⟨w,here,rfl⟩ := List.mem_map.mp hit
        exact (unit_exact a w).mpr (decide_eq_false (fun h => absent (h ▸ here)))
      have rejected : PhaseJoin.AffineWidthTwo.implies (seen.map unit ++ [],unit v) ≠ true := by
        intro test
        have off := (unit_exact a v).mp ((PhaseJoin.AffineWidthTwo.implies_exact _ _).mp test a model)
        simp [a] at off
      have next : (rest ++ v :: seen).Nodup := (List.perm_middle (a := v)).nodup_iff.mpr noDup
      simp only [List.map_cons,List.foldl_cons,AffineRelativeBasis.step,ite_eq_right rejected,
        List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (v :: seen) next
  simpa only [AffineRelativeBasis.select,List.map_nil,List.append_nil] using run vs [] (by simpa using distinct)

theorem common_endpoint_old_rank (n : Nat) :
    (localInterface (star n) (List.range n)).length = n := by
  change (AffineRelativeBasis.select (directions (localCore (star n) (List.range n)))
    ((star n).map (fragment (List.range n)))).length = n
  rw [star_has_no_local_rows,star_units]
  change (AffineRelativeBasis.select [] ((List.range n).map unit)).length = n
  rw [independent_units _ List.nodup_range,List.length_map,List.length_reverse,List.length_range]

theorem common_endpoint_projected_rank (n : Nat) (nonempty : 0 < n) :
    (projectionInterface (star n) (List.range n)).length ≤ 1 := by
  refine (interface_cap_iff _ _ 1).mpr ⟨[unit 0],le_rfl,?_⟩
  intro t hom
  have zero : (star n).Holds (fun _ => 0) := by
    intro e used
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    rfl
  have proj := (translated _ (fun _ => 0) t (projected_preserves zero (List.range n))).mpr
    (by simpa only [add_zero] using hom)
  obtain ⟨b,fit,agrees⟩ := (projected_exact (star n) (List.range n) t).mp proj
  have link (v : Nat) (used : v ∈ List.range n) : t v = b n :=
    (agrees v used).symm.trans (linked (fit ⟨[v,n],false⟩ (List.mem_map_of_mem used)))
  have atZero := link 0 (List.mem_range.mpr nonempty)
  rw [star_units]
  constructor
  · intro selected e used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    have anchor := (unit_exact t 0).mp (selected (unit 0) List.mem_cons_self)
    exact (unit_exact t v).mpr ((link v hv).trans (atZero.symm.trans anchor))
  · intro all e used
    have same : e = unit 0 := List.mem_singleton.mp used
    exact same.symm ▸ all (unit 0) (List.mem_map_of_mem (List.mem_range.mpr nonempty))

theorem shared_sat : Satisfiable (coupled true) := by
  refine ⟨fun _ => true,?_,by decide⟩
  intro e used
  simp only [coupled,shared,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide

theorem shared_unsat : ¬ Satisfiable (coupled false) := by
  rintro ⟨a,base,good⟩
  have x := linked (base ⟨[0,2],false⟩ (by simp [coupled,shared]))
  have y := linked (base ⟨[1,2],false⟩ (by simp [coupled,shared]))
  have z := linked (base ⟨[2,3],false⟩ (by simp [coupled,shared]))
  have holds := (CNF.eval_eq_true_iff ..).mp good
  have positive := holds [(0,true),(1,true)] (by simp [coupled,formula])
  have negative := holds [(2,false),(3,false)] (by simp [coupled,formula])
  cases h : a 2
  · simp [Literal.eval,Clause.eval_cons,Clause.eval_nil,x,y,h] at positive
  · simp [Literal.eval,Clause.eval_cons,Clause.eval_nil,← z,h] at negative

theorem independent_sat : Satisfiable independent := by
  refine ⟨fun _ => true,?_,by decide⟩
  intro e used
  simp only [independent,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> decide

theorem remote_equation_reduces_rank :
    (localInterface shared [0,1]).length = 2 ∧ (projectionInterface shared [0,1]).length = 1 := by
  decide +kernel

theorem independent_links_keep_rank :
    (localInterface independent.1 [0,1]).length = 2 ∧
      (projectionInterface independent.1 [0,1]).length = 2 := by decide +kernel

/-- info: ((none, none), some true, some false, none) -/
#guard_msgs in
#eval ((ParityInterface.ParityPorts.attempt (coupled true),ParityInterface.ParityPorts.attempt (coupled false)),
  (ProjectedPorts.attempt (coupled true),ProjectedPorts.attempt (coupled false),ProjectedPorts.attempt independent))

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves ParityInterface.Controls.cyclic_entry_regression.1,
    attempt_preserves ParityInterface.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Controls
