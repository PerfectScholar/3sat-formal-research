import ResidualProjectionWidthCertificate
import ResidualLiteralSelectorRun
import ResidualWidthThreeExamples

namespace CanonicalResidual.ProjectionWidth

open Cslib.Logic.PL

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

private def pairExample : CNF Nat :=
  [[(0, true), (1, true), (2, true)],
   [(0, false), (1, true), (3, true)],
   [(0, false), (2, true), (4, true)]]

private def firstRow : Clause Nat := [(1, true), (2, true)]

private theorem pair_phase : BoundedPivot.phase (pairExample, 0) false = [firstRow] := by decide +kernel

theorem pair_two_literals :
    (∀ a, projects (pairExample, 0) a =
      (pairExample.restrict 0 (!firstRow.eval a)).eval a) ∧
    LiteralSelector.pickSelector (pairExample, 0) = none := by
  exact ⟨fun a => by simpa using one_row_selector pair_phase a, by decide +kernel⟩

private def pairOutput : CNF Nat := WidthThreeProjection.clean
  (BoundedPivot.outsideRows (pairExample, 0) ++
    (BoundedPivot.phase (pairExample, 0) true).map (firstRow ++ ·))

theorem pair_width_three : WidthThree (pairExample, 0) := by
  refine ⟨pairOutput, ?_, ?_, fun a => ?_⟩
  · intro r used
    exact of_decide_eq_true (List.all_eq_true.mp
      (show pairOutput.all (fun r => decide (r.length ≤ 3)) = true by decide +kernel) r used)
  · intro v used
    simpa using List.all_eq_true.mp
      (show pairOutput.vars.all (visible (pairExample, 0)).contains = true by decide +kernel) v used
  · rw [pairOutput, WidthThreeProjection.clean_eval]
    exact Bool.eq_iff_iff.mp (one_row_exact pair_phase a)

private def cycleData (v : Nat) : Nat × List Nat :=
  ([(8, [0, 10, 12, 120]), (25, [9, 17, 29, 120]), (56, [24, 48, 120, 43]),
    (113, [49, 97, 112, 87]), (96, [97, 104, 36, 66]), (64, [65, 66, 4, 88]),
    (0, [1, 2, 4, 56])] : List (Nat × List Nat)).getD v (0, [])

private def fromMask (m : Nat) : TernaryTable.Sample := (List.range 7).filter m.testBit

private def cycleCertificate (v : Nat) : Certificate :=
  (fromMask (cycleData v).1, (cycleData v).2.map fromMask)

private theorem cycle_name {v : Nat} (used : v ∈ WidthThreeProjection.signedCycle.vars) : v < 7 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show WidthThreeProjection.signedCycle.vars.all (fun v => decide (v < 7)) = true by decide +kernel) v used)

theorem cycle_width_obstruction (v : Nat) (used : v ∈ WidthThreeProjection.signedCycle.vars) :
    ¬ WidthThree (WidthThreeProjection.signedCycle, v) := by
  have checked : ∀ i : Fin 7,
      check ((WidthThreeProjection.signedCycle, i.val), cycleCertificate i.val) = true := by
    decide +kernel
  exact check_sound (checked ⟨v, cycle_name used⟩)

theorem cycle_width_four (v : Nat) (used : v ∈ WidthThreeProjection.signedCycle.vars) :
    Representable 4 (visible (WidthThreeProjection.signedCycle, v))
      (fun a => projects (WidthThreeProjection.signedCycle, v) a = true) := by
  let p : BoundedPivot.Input := (WidthThreeProjection.signedCycle, v)
  refine ⟨BoundedPivot.output p, ?_, ?_, fun a => (BoundedPivot.output_exact p a).trans (projects_iff p a).symm⟩
  · have checked : ∀ i : Fin 7,
        (BoundedPivot.output (WidthThreeProjection.signedCycle, i.val)).all (fun r => decide (r.length ≤ 4)) =
          true := by decide +kernel
    intro r member
    exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨v, cycle_name used⟩) r member)
  · intro x member
    obtain ⟨r, hr, b, hb⟩ := CNF.mem_vars.mp member
    have literal := BoundedPivot.output_literals (List.mem_flatten.mpr ⟨r, hr, hb⟩)
    obtain ⟨q, hq, seen⟩ := List.mem_flatten.mp literal
    exact mem_visible.mpr ⟨CNF.mem_vars.mpr ⟨q, hq, b, seen⟩,
      fun eq => BoundedPivot.output_notMem p (eq ▸ member)⟩

private def cycleRow (v : Nat) : Clause Nat :=
  [((v + 1) % 7, decide ((v + 1) % 7 < 3)), ((v + 3) % 7, decide ((v + 3) % 7 < 3))]

theorem cycle_two_literal_selection (v : Nat) (used : v ∈ WidthThreeProjection.signedCycle.vars) :
    ∀ a, projects (WidthThreeProjection.signedCycle, v) a =
      (WidthThreeProjection.signedCycle.restrict v
        (if (cycleRow v).eval a then decide (v < 3) else !(decide (v < 3)))).eval a := by
  have phases : ∀ i : Fin 7,
      BoundedPivot.phase (WidthThreeProjection.signedCycle, i.val) (decide (i.val < 3)) = [cycleRow i.val] := by
    decide +kernel
  intro a
  exact one_row_selector (phases ⟨v, cycle_name used⟩) a

end CanonicalResidual.ProjectionWidth

#print axioms CanonicalResidual.ProjectionWidth.pair_two_literals
#print axioms CanonicalResidual.ProjectionWidth.pair_width_three
#print axioms CanonicalResidual.ProjectionWidth.cycle_width_obstruction
#print axioms CanonicalResidual.ProjectionWidth.cycle_width_four
#print axioms CanonicalResidual.ProjectionWidth.cycle_two_literal_selection
