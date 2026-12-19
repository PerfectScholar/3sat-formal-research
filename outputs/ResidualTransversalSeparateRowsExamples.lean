import ResidualTransversalSeparateRowsNative
import ResidualTransversalClassRelaxationExamples
import ResidualSemanticSupportChoiceLearning

namespace CanonicalResidual.ConflictTransversal.ClassRelaxation.SeparateRows

open Cslib.Logic.PL

theorem controls_separated_with_same_row_colors :
    Separated (labeled (spread yesCNF)) ∧ Separated (labeled (spread noCNF)) ∧
      rowColors (labeled (spread yesCNF)) = rowColors (labeled (spread noCNF)) := by
  exact ⟨spread_separated _ (by simp [yesCNF]),spread_separated _ (by simp [noCNF]),by decide +kernel⟩

theorem controls_retain_both_exceptions :
    Exception (labeled (spread yesCNF)) (Sum.inl 0) (0,0) (9,0) ∧
      Exception (labeled (spread yesCNF)) (Sum.inl 2) (3,0) (7,1) ∧
      Exception (labeled (spread noCNF)) (Sum.inl 0) (0,0) (9,0) ∧
      Exception (labeled (spread noCNF)) (Sum.inl 2) (3,0) (10,1) := by
  unfold Exception HasColor Adjacent
  simp only [← List.contains_iff_mem]
  decide +kernel

theorem controls_retain_opposite_answers :
    HasTransversal (labeled (spread yesCNF)).1 ∧ ¬ HasTransversal (labeled (spread noCNF)).1 := by
  change HasTransversal (encode (spread yesCNF)) ∧ ¬ HasTransversal (encode (spread noCNF))
  rw [encode_exact,encode_exact,spread_exact yesCNF (by simp [yesCNF]),spread_exact noCNF (by simp [noCNF])]
  simpa only [labeled,encode_exact] using controls_have_different_answers

set_option maxHeartbeats 1000000 in
theorem controls_move_in_unary_pass :
    SemanticSupport.FloodClosure.advance 1 (spread yesCNF) ≠ spread yesCNF ∧
      SemanticSupport.FloodClosure.advance 1 (spread noCNF) ≠ spread noCNF := by
  decide +kernel

end CanonicalResidual.ConflictTransversal.ClassRelaxation.SeparateRows
