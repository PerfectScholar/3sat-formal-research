import ResidualColourPairRigidSelectorTripleContext
import ResidualColourPairRigidSelectorTriplePeelControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleContext.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open TernaryMixedRelation (Point Table pointOf liftPoint)

namespace Old
export CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel.Controls
  (boundary slice relation local_strategy mixed_parity refuses_one_row)
end Old

namespace Worker
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState solveBlock solve_block_exact)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel
  (retire names)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile
  (Model pinned pinned_exact complete complete_of_local_bound complete_exact encode)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel
  (sides candidates candidates_mem)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleContext
  (live live_iff cells read read_complete_of_bound report_exact summarize pick picks_accepted_side)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleContext.Refutation
  (refutes refutes_sound refutes_of_narrow_inconsistent binaryFrame)
end Worker

namespace Relative
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleRelative
  (separated separated_iff clashes clashes_iff choose failure_iff build represented encode_values)
end Relative

set_option maxHeartbeats 1700000

def exterior (flip : Bool) : Mixed :=
  ([⟨[4,0,1,2],false⟩], [[(4,false),(0,false)], [(4,false),(1,false),(4,flip)]])

def combined (flip : Bool) : Mixed :=
  ((Old.slice false).1 ++ (exterior flip).1,(Old.slice false).2 ++ (exterior flip).2)

def exteriorTruth (flip : Bool) (b : Point) : Bool :=
  (!(TernaryMixedRelation.parity b) || !b.1) &&
    (flip || (!(TernaryMixedRelation.parity b) || !b.2.1))

theorem exterior_shape (flip : Bool) :
    Worker.localState (combined flip) [3] = Old.slice false ∧
      Worker.retire (combined flip) [3] = exterior flip := ⟨rfl,rfl⟩

private theorem exterior_model (flip : Bool) (a : Nat → Bool) :
    Worker.Model (exterior flip) a ↔
      a 4 = TernaryMixedRelation.parity (pointOf Old.boundary a) ∧ exteriorTruth flip (pointOf Old.boundary a) = true := by
  simp only [Worker.Model,exterior,AffineSystem.Holds,List.forall_mem_singleton,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,CNF.eval_cons,CNF.eval_nil,
    Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,Bool.and_true,pointOf,Old.boundary,
    exteriorTruth,TernaryMixedRelation.parity,Bool.add_eq_xor]
  generalize a 0 = x, a 1 = y, a 2 = z, a 4 = w
  cases flip <;> cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem exterior_extends (flip : Bool) (b : Point) :
    Satisfiable (Worker.pinned (exterior flip) Old.boundary b) ↔ exteriorTruth flip b = true := by
  rw [Worker.pinned_exact]
  constructor
  · rintro ⟨a,model,values⟩
    rw [← values]
    exact ((exterior_model flip a).mp model).2
  · intro allow
    let a : Nat → Bool := fun v => if v = 4 then TernaryMixedRelation.parity b else liftPoint Old.boundary b v
    have values : pointOf Old.boundary a = b := by rcases b with ⟨x,y,z⟩; rfl
    refine ⟨a,(exterior_model flip a).mpr ⟨?_,?_⟩,values⟩
    · rw [values]
      rfl
    · simpa only [values] using allow

private theorem grounded_width (flip : Bool) (p : Point) :
    ((Worker.pinned (exterior flip) Old.boundary p).1.all fun e => decide (e.vars.length ≤ 2)) = true ∧
      ((Worker.pinned (exterior flip) Old.boundary p).2.all fun r => decide (r.length ≤ 2)) = true := by
  rcases p with ⟨x,y,z⟩
  cases flip <;> cases x <;> cases y <;> cases z <;> decide +kernel

theorem exact_exterior_refutation (flip : Bool) (b : Point) :
    Worker.refutes (Worker.pinned (exterior flip) Old.boundary b) = !(exteriorTruth flip b) := by
  cases permitted : exteriorTruth flip b
  · change Worker.refutes (Worker.pinned (exterior flip) Old.boundary b) = true
    let s := Worker.pinned (exterior flip) Old.boundary b
    have narrow : ∀ e ∈ s.1,e.vars.length ≤ 2 := fun e seen =>
      of_decide_eq_true ((List.all_eq_true.mp (grounded_width flip b).1) e seen)
    have same : Worker.binaryFrame s = s.2 := List.filter_eq_self.mpr fun r seen =>
      (List.all_eq_true.mp (grounded_width flip b).2) r seen
    apply Worker.refutes_of_narrow_inconsistent narrow
    rw [same]
    exact fun sat => Bool.false_ne_true (permitted.symm.trans ((exterior_extends flip b).mp sat))
  · change Worker.refutes (Worker.pinned (exterior flip) Old.boundary b) = false
    exact Bool.eq_false_iff.mpr fun no =>
      Worker.refutes_sound no ((exterior_extends flip b).mpr permitted)

abbrev observations (flip : Bool) := Worker.read 1 (Old.slice false) (exterior flip) Old.boundary

private theorem oneRow : (Old.slice false).1.length ≤ 1 := by decide

private theorem binary : ∀ r ∈ (Old.slice false).2,r.length ≤ 2 := by
  change ∀ r ∈ ([[(3,false),(0,false)],[(3,false),(1,false)]] : CNF Nat),r.length ≤ 2
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> decide

theorem cell_values (flip value : Bool) (b : Point) :
    b ∈ Worker.cells (observations flip) value ↔ exteriorTruth flip b = true ∧ Old.relation false b = value := by
  have full := (Worker.complete_exact ..).mp (Worker.complete_of_local_bound
    (s := Old.slice false) (p := Old.boundary) oneRow binary) b
  obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp full
  have same : answer = Old.relation false b :=
    Bool.eq_iff_iff.mpr ((Worker.solve_block_exact found).trans (Old.local_strategy false b))
  rw [Worker.report_exact,Worker.live_iff,exact_exterior_refutation,found,Option.some.injEq,same]
  cases exteriorTruth flip b <;> simp

private theorem keeps_positive (flip : Bool) (p : Point) :
    Old.relation false p = true → exteriorTruth flip p = true := by
  rcases p with ⟨a,b,c⟩
  cases flip <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem positive_unchanged (flip : Bool) :
    (Worker.cells (observations flip) true).contains = Old.relation false := by
  funext b
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,cell_values]
  exact ⟨And.right,fun h => ⟨keeps_positive flip b h,h⟩⟩

theorem excluded_hole_kept_out (flip : Bool) :
    (false,true,false) ∈ Worker.cells (observations flip) false ↔ flip = true := by
  rw [cell_values]
  cases flip <;> decide +kernel

private theorem thin_reports (flip : Bool) :
    Worker.complete (observations flip) = true :=
  Worker.read_complete_of_bound (exterior := exterior flip) (p := Old.boundary) oneRow binary

private theorem valid_tables (flip : Bool) :
    Relative.separated (Worker.cells (observations flip) true) (Worker.cells (observations flip) false) = true := by
  apply (Relative.separated_iff ..).mpr
  intro b rejected accepted
  have h := ((cell_values ..).mp rejected).2
  have j := ((cell_values ..).mp accepted).2
  exact Bool.false_ne_true (h.symm.trans j)

private theorem empty_negative : Worker.cells (observations false) false = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b present
  obtain ⟨ext,miss⟩ := (cell_values ..).mp present
  have equal : exteriorTruth false b = Old.relation false b := by
    simp [exteriorTruth,Old.relation]
  exact Bool.false_ne_true (miss.symm.trans (equal ▸ ext))

theorem one_sign_changes_relative_peel :
    Worker.summarize 1 (Old.slice false) (exterior false) Old.boundary =
      some (Worker.encode Old.boundary (Worker.cells (observations false) true) none) ∧
    Worker.summarize 1 (Old.slice false) (exterior true) Old.boundary = none := by
  have works : Relative.choose (Worker.cells (observations false) true) (Worker.cells (observations false) false) =
      some none := by
    rw [Relative.choose,ite_eq_left (valid_tables false),empty_negative]
    rfl
  have hole : Relative.clashes (Worker.cells (observations true) true) (Worker.cells (observations true) false) = true := by
    apply (Relative.clashes_iff ..).mpr
    refine ⟨(false,true,false),(excluded_hole_kept_out true).mpr rfl,?_,?_⟩
    · intro h
      have present := List.contains_iff_mem.mpr h
      rw [positive_unchanged] at present
      contradiction
    · intro i
      apply List.contains_iff_mem.mp
      rw [positive_unchanged]
      have neighbors : ∀ j,Old.relation false (TernaryMixedRelation.toggle (false,true,false) j) = true := by
        decide +kernel
      exact neighbors i
  have fails : Relative.choose (Worker.cells (observations true) true) (Worker.cells (observations true) false) =
      none := (Relative.failure_iff (valid_tables true)).mpr ⟨hole,by simpa only [positive_unchanged] using Old.mixed_parity⟩
  exact ⟨by simp only [Worker.summarize,thin_reports,ite_true,Relative.build,works,Option.map_some],
    by simp only [Worker.summarize,thin_reports,ite_true,Relative.build,fails,Option.map_none]⟩

theorem phase_counts :
    (Worker.live (exterior false) Old.boundary).length = 5 ∧
      (Worker.live (exterior true) Old.boundary).length = 6 := by
  have h (flip : Bool) : Worker.live (exterior flip) Old.boundary =
      TernaryMixedRelation.points.filter (exteriorTruth flip) := by
    unfold Worker.live
    apply List.filter_congr
    intro b _
    rw [exact_exterior_refutation,Bool.not_not]
  rw [h false,h true]
  decide +kernel

theorem fills_a_blocked_point :
    Relative.represented (Worker.cells (observations false) true) none (false,true,false) = true ∧
      exteriorTruth false (false,true,false) = false := by
  refine ⟨?_,by decide⟩
  have neighbors : ∀ i,Old.relation false (TernaryMixedRelation.toggle (false,true,false) i) = true := by
    decide +kernel
  have hull := (TernaryMixedRelation.pairClosures_exact (Old.relation false) (false,true,false)).mpr
    (Or.inr neighbors)
  change CNF.eval (TernaryMixedRelation.reads (false,true,false))
    ((TernaryMixedRelation.pairClosures (Worker.cells (observations false) true).contains).dedup) = true
  rw [positive_unchanged]
  simpa only [CNF.eval_eq_true_iff,List.mem_dedup] using hull


theorem selected_cut_recovers (layout : Worker.sides (combined false) Old.boundary = [[4],[3]]) :
    (Worker.pick 1 (combined false)).isSome = true := by
  have valid : Old.boundary ∈ Worker.candidates (Worker.names (combined false)) := by
    apply Worker.candidates_mem.mpr
    decide +kernel
  exact Worker.picks_accepted_side (ns := [3]) valid (by simp [layout]) (by simp [layout])
    (by simpa only [(exterior_shape false).1,(exterior_shape false).2] using one_sign_changes_relative_peel.1)

/-- info: ([[4], [3]], [[4], [3]]) -/
#guard_msgs in
#eval (Worker.sides (combined false) Old.boundary,Worker.sides (combined true) Old.boundary)

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves TriplePeel.Controls.cyclic_entry_regression.1,
    attempt_preserves TriplePeel.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleContext.Controls

