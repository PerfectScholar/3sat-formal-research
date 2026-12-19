import ResidualChainResourceTicketPairErase
import ResidualChainResourceTicketCoveredLinear
import ResidualPairUniversalEraseLinearSmall
import ResidualPairUniversalEraseImage

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PairErase.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open LiveDemand

set_option maxHeartbeats 800000

def source (flip : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],
    [(1,false),(3,flip),(5,true)],[(2,false),(4,false),(5,false)]]

theorem source_linear (flip : Bool) : HornPair.LinearThree (source flip) := by
  unfold HornPair.LinearThree
  cases flip <;> decide +kernel

theorem sign_changes_pair (flip : Bool) : PairUniversalErase.safe (source flip,(0,1)) = !flip := by
  cases flip <;> decide +kernel

private theorem good_both : PureSweep.BothSigns (source false) := by
  unfold PureSweep.BothSigns
  decide +kernel

private theorem good_nonhorn : ¬ Orientation.Renamable (source false) := by
  intro yes
  have check := (Orientation.solve_checks _).mpr yes
  have fail : TwoSAT.solve (Orientation.checks (source false)) = false := by decide +kernel
  rw [fail] at check
  contradiction

private theorem good_model : (source false).Satisfiable := ⟨fun v => v == 1,by decide +kernel⟩

theorem flipped_exterior_blocks_all : (PairProjection.outsideRows (source true,(0,1))).eval (fun _ => false) = true ∧
    ¬ ∃ x y : Bool,(PairProjection.localRows (source true,(0,1))).eval
      (PairUniversalErase.assign (0,1) (fun _ => false) x y) = true := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨x,y,hit⟩
  have fail (x y : Bool) : (PairProjection.localRows (source true,(0,1))).eval
      (PairUniversalErase.assign (0,1) (fun _ => false) x y) = false := by cases x <;> cases y <;> decide +kernel
  exact Bool.false_ne_true ((fail x y).symm.trans hit)

attribute [local irreducible] Barrier.raw CoveredProjection.inspect in
theorem actual_covered_declines : CoveredProjection.inspect 3 (Barrier.raw 3 (source false)) = none := by
  have many : 3 < (source false).distinctVars.length := by decide +kernel
  exact (CoveredLinear.all_inspections_decline (source_linear false) good_both many good_nonhorn).2.2.2

attribute [local irreducible] prepare Barrier.raw CoveredProjection.reduce in
theorem actual_pair_support : (reduce (Barrier.raw 3 (source false))).distinctVars.length ≤ 3 := by
  let f := source false
  have shape := source_linear false
  have old := CoveredLinear.covered_recovers_exactly (cap := 3) shape good_both
  obtain ⟨s,injective,imageEq⟩ := CoveredLinear.payload_image_witness 3 (CoveredPivot.Linear.exact_three shape)
  have shape' := CoveredPivot.Linear.image_linear shape injective
  have both' := CoveredPivot.Linear.image_both (s := s) good_both
  have n : (CoveredPivot.Linear.image s f).length ≤ 4 := by
    apply (List.dedup_sublist _).length_le.trans
    rw [List.length_map]
    decide +kernel
  have zero : 0 ∈ f.vars := by decide +kernel
  have one : 1 ∈ f.vars := by decide +kernel
  have enabled : PairUniversalErase.safe (f,(0,1)) = true := by simpa only [Bool.not_false] using sign_changes_pair false
  rw [reduce,old,imageEq]
  exact PairUniversalErase.Linear.closure_small_of_four shape' both' n
    (PairUniversalErase.image_live (s := s) zero) (PairUniversalErase.image_live (s := s) one)
    (PairUniversalErase.image_safe injective zero one enabled)

attribute [local irreducible] inspect prepare Barrier.raw checked Split.shapeCheck Split.encode Barrier.pad in
theorem actual_pair_accepts : inspect 3 (Barrier.raw 3 (source false)) = some true := by
  have shape := CoveredPivot.Linear.exact_three (source_linear false)
  have accepted : Split.shapeCheck (Barrier.raw 3 (source false)) = true := by
    rw [Barrier.raw]
    exact Split.encode_shape _ (Barrier.pad_width 3 shape)
  have ok := ((Split.shapeCheck_exact (Barrier.raw 3 (source false))).mp accepted).1
  have reached := inspect_small ok actual_pair_support
  cases h : inspect 3 (Barrier.raw 3 (source false)) with
  | none => simp [h] at reached
  | some b =>
    have yes := (inspect_exact h).mpr ((Barrier.raw_sat 3 _).mpr good_model)
    simp [yes]

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PairErase.Controls
