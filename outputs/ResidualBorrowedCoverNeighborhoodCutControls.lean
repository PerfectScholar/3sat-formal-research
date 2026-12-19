import ResidualBorrowedCoverNeighborhoodCutSolver
import ResidualBorrowedCoverSharedNeighborhoodControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)

set_option maxRecDepth 19500
set_option maxHeartbeats 0

def crossing : Rows :=
  Oriented.exclusiveGroup [1,2] ++ Oriented.exclusiveGroup [5,7] ++
  Oriented.exclusiveGroup [6,8] ++ Oriented.exclusiveGroup [3,4] ++
  Oriented.exclusiveGroup [9,10] ++
  [[(1,false),(5,false)],[(2,false),(6,false)],[(1,false),(3,false)],
    [(2,false),(3,false)],[(1,false),(9,false)]]

private def optionRemains (js : List Job) (v : Nat) : Bool := js.any fun j => j.1 == v

private abbrev count (f : Rows) := (domains f).length

private theorem shared_stays :
    SharedNeighborhood.push (collisions crossing) (count crossing) (catalogue crossing) =
      catalogue crossing :=
  beq_iff_eq.mp (by decide +kernel)

theorem prior_cut_misses_crossing : SharedNeighborhood.solveShared crossing = none := by
  unfold SharedNeighborhood.solveShared SharedNeighborhood.normalized SharedNeighborhood.settle
  rw [Function.iterate_fixed shared_stays]
  decide +kernel

private def firstCut := cut (collisions crossing) (count crossing) (catalogue crossing)

private theorem firstCut_stays : cut (collisions crossing) (count crossing) firstCut = firstCut :=
  beq_iff_eq.mp (by decide +kernel)

private theorem crossing_closed : normalized crossing = firstCut := by
  unfold normalized close
  have size : (catalogue crossing).length = 9 + 1 := by decide +kernel
  rw [size, Function.iterate_succ_apply]
  change (cut (collisions crossing) (count crossing))^[9] firstCut = firstCut
  exact Function.iterate_fixed firstCut_stays 9

theorem crossing_collapses :
    optionRemains (SharedNeighborhood.push (collisions crossing) (count crossing)
      (catalogue crossing)) 3 = true ∧
    optionRemains (cut (collisions crossing) (count crossing) (catalogue crossing)) 3 = false ∧
    ((solveCut crossing).getD none).isSome = true := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · rw [shared_stays]
    decide +kernel
  · unfold solveCut
    rw [crossing_closed]
    decide +kernel

private theorem escape_stays :
    cut (collisions SharedNeighborhood.escape) (count SharedNeighborhood.escape)
      (catalogue SharedNeighborhood.escape) = catalogue SharedNeighborhood.escape :=
  beq_iff_eq.mp (by decide +kernel)

theorem opposed_choices_remain :
    solveCut SharedNeighborhood.escape = none ∧
      SharedNeighborhood.escape.eval (fun v => [1,7,6,4].contains v) = true := by
  refine ⟨?_, SharedNeighborhood.distinct_conflicts_escape.2.2⟩
  unfold solveCut normalized close
  rw [Function.iterate_fixed escape_stays]
  decide +kernel

private def oddJob (v r : Nat) : Job := (v, rowKey r, rowKey v)

private def oddRows : List Clause' := [rowKey 0, rowKey 1, rowKey 2]

private def oddBoard : List Job :=
  [oddJob 1 0, oddJob 2 0, oddJob 3 1, oddJob 4 1, oddJob 5 2, oddJob 6 2]

private def oddDenials : Rows :=
  [[(1,false),(3,false)], [(1,false),(5,false)], [(3,false),(5,false)],
    [(2,false),(4,false)], [(2,false),(6,false)], [(4,false),(6,false)]]

private theorem odd_scope : InScope oddRows oddBoard := by
  intro j hj
  simp only [oddBoard, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [oddRows, leftKey, oddJob]

private theorem odd_options {j : Job} {r : Nat} (hj : j ∈ oddBoard) (hr : leftKey j = rowKey r) :
    j = oddJob (2 * r + 1) r ∨ j = oddJob (2 * r + 2) r := by
  simp only [oddBoard, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [leftKey, oddJob, rowKey, List.cons.injEq, Prod.mk.injEq, and_true] at hr
    subst r
    first | exact Or.inl rfl | exact Or.inr rfl

private theorem odd_distinct {x y i j : Nat} (apart : i ≠ j) :
    leftKey (oddJob x i) ≠ leftKey (oddJob y j) := by
  intro same
  apply apart
  simpa [leftKey, oddJob, rowKey] using same

private theorem odd_board_has_no_safe_match :
    ¬ ∃ selected, Full oddRows oddBoard selected ∧ Safe oddDenials selected := by
  rintro ⟨selected, full, safe⟩
  have covers {row : Clause'} (member : row ∈ oddRows) : ∃ j ∈ selected, leftKey j = row :=
    full_uses_row (by simp [oddRows, rowKey]) odd_scope full member
  obtain ⟨a, ha, keyA⟩ := covers (show rowKey 0 ∈ oddRows by simp [oddRows])
  obtain ⟨b, hb, keyB⟩ := covers (show rowKey 1 ∈ oddRows by simp [oddRows])
  obtain ⟨c, hc, keyC⟩ := covers (show rowKey 2 ∈ oddRows by simp [oddRows])
  rcases odd_options (full.available ha) keyA with rfl | rfl <;>
    rcases odd_options (full.available hb) keyB with rfl | rfl <;>
    rcases odd_options (full.available hc) keyC with rfl | rfl
  all_goals
    first
    | exact Bool.false_ne_true (safe _ ha _ hb (odd_distinct (by decide))).symm
    | exact Bool.false_ne_true (safe _ ha _ hc (odd_distinct (by decide))).symm
    | exact Bool.false_ne_true (safe _ hb _ hc (odd_distinct (by decide))).symm

theorem odd_board_keeps_every_option :
    reaches 3 oddBoard = true ∧ (cut oddDenials 3 oddBoard == oddBoard) = true ∧
      ¬ ∃ selected, Full oddRows oddBoard selected ∧ Safe oddDenials selected :=
  ⟨by decide +kernel, by decide +kernel, odd_board_has_no_safe_match⟩

#print axioms prior_cut_misses_crossing
#print axioms crossing_collapses
#print axioms opposed_choices_remain
#print axioms odd_board_keeps_every_option

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut
