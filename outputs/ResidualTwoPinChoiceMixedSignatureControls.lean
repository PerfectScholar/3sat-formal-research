import ResidualTwoPinChoiceMixedSignatureNative
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.MixedSignature

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl paired_source_answer)

private def queries : List Query :=
  [((0,true),(3,true)),((1,false),(2,false)),((1,false),(5,false)),
    ((4,false),(2,false)),((4,false),(5,false)),((3,true),(0,false)),
    ((11,true),(13,false)),((1,false),(4,false)),((0,true),(0,false))]

private def run (b : Bool) : List Bool := queries.map (fun q => answer ((b,selectors visit),q))

theorem five_distinct_exclusions :
    (missing (selectors visit)).length = 5 ∧ (missing (selectors visit)).Nodup := by
  decide +kernel

theorem paired_signature_replay :
    run false = [false,false,false,false,false,true,true,true,false] ∧
      run true = [true,true,true,true,true,true,true,true,false] := by
  decide +kernel

theorem paired_signature_semantics (flip : Bool) (q : Query) :
    answer ((flip,selectors visit),q) = true ↔
      ∃ a : Nat → Bool,(image (sourceControl flip)).eval a = true ∧
        a q.1.1 = q.1.2 ∧ a q.2.1 = q.2.2 := by
  have shape : (sourceControl flip).IsExactThreeDistinct := by
    cases flip <;> decide +kernel
  exact answer_exact_query shape visit_inj
    (by rw [image,compile_exact]) (paired_source_answer flip).symm q

theorem identical_plant_distinct_main_pin (flip : Bool) :
    (image (sourceControl flip)).eval planted = true ∧
      (ExtendsAt (image (sourceControl flip)) (fun _ => true) 0 3 ↔ flip = true) := by
  refine ⟨planted_model _,?_⟩
  exact (paired_signature_semantics flip ((0,true),(3,true))).symm.trans
    (by cases flip <;> decide +kernel)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.MixedSignature
