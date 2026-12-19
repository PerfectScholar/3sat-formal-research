import ResidualJointParityLower
import AffineProjectionBlowup

/-! Transfer the established affine-literal clause bound to the coupled selector projection. -/
namespace CanonicalResidual.PhaseJoin.JointParityLower

open Cslib.Logic.PL
open Cofactor (Assignment AgreesOutside)
open AffinePivotDefect (F₂)

private def wordAssignment {n : Nat} (x : AffineProjectionBlowup.Word n) : Assignment := fun v =>
  if h : v/4<n then
    if v%4=2 then decide ((x ⟨v/4,h⟩).1 = 1) else if v%4=3 then decide ((x ⟨v/4,h⟩).2 = 1) else false
  else false

private theorem word_left {n : Nat} (x : AffineProjectionBlowup.Word n) (i : Fin n) :
    wordAssignment x (visible i false) = decide ((x i).1=1) := by
  have div : visible i false /4 = i := by simp [visible]; omega
  have mode : visible i false %4 = 2 := by simp [visible]
  simp [wordAssignment,div,mode,i.isLt]

private theorem word_right {n : Nat} (x : AffineProjectionBlowup.Word n) (i : Fin n) :
    wordAssignment x (visible i true) = decide ((x i).2=1) := by
  have div : visible i true /4 = i := by simp [visible]; omega
  have mode : visible i true %4 = 3 := by simp [visible]
  simp [wordAssignment,div,mode,i.isLt]

private theorem passes_word {n : Nat} (x : AffineProjectionBlowup.Word n) :
    passes n (wordAssignment x) ↔ AffineProjectionBlowup.Goal x := by
  constructor
  · rintro ⟨i,hi,left,right⟩
    let j : Fin n := ⟨i,hi⟩
    exact ⟨j,Prod.ext (of_decide_eq_true ((word_left x j).symm.trans left))
      (of_decide_eq_true ((word_right x j).symm.trans right))⟩
  · rintro ⟨i,ok⟩
    have left : (x i).1 = (1 : F₂) := congrArg Prod.fst ok
    have right : (x i).2 = (1 : F₂) := congrArg Prod.snd ok
    exact ⟨i,i.isLt,(word_left x i).trans (decide_eq_true left),(word_right x i).trans (decide_eq_true right)⟩

theorem projection_affine_literal_lower (n : Nat) (fc : List (AffineProjectionBlowup.Clause n))
    (exactOn : ∀ x : AffineProjectionBlowup.Word n, AffineProjectionBlowup.Holds fc x ↔
      ∃ b : Assignment, AgreesOutside (names n) b (wordAssignment x) ∧ AffineUnitPropagation.Holds (family n) b) :
    3^n ≤ fc.length * 2^n :=
  AffineProjectionBlowup.clauses_times_cube_bound fc fun x =>
    (exactOn x).trans ((family_projection n (wordAssignment x)).trans (passes_word x))

end CanonicalResidual.PhaseJoin.JointParityLower

#print axioms CanonicalResidual.PhaseJoin.JointParityLower.projection_affine_literal_lower
