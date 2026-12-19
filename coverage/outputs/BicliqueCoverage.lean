
import BicliqueRelay
import ResidualSemanticSupportChoiceLearningNative
import ResidualChoiceHallInducedNative

namespace CanonicalResidual.Coverage.BicliqueRelay

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit SemanticSupport

/-- A supplied decomposition exposes the whole dense binary block and certifies
the remaining occurrence budget. Recognition is not part of this certificate. -/
structure Block (f : CNF Nat) where
  keep : CNF Nat
  base : Nat
  left : List Nat
  right : List Nat
  source : f = keep ++ binaryBlock left right
  width : ∀ r ∈ keep, r.length ≤ 3
  oldNames : ∀ v ∈ keep.vars, v < base
  oldPorts : ∀ v ∈ left ++ right, v < base
  unique : (left ++ right).Nodup
  bound : ∀ v, keep.vars.count v ≤ 3
  budget : ∀ v ∈ left ++ right, keep.vars.count v ≤ 2

namespace Block

def rewritten {f : CNF Nat} (p : Block f) : CNF Nat :=
  p.keep ++ route p.base p.left p.right

def input {f : CNF Nat} (p : Block f) : Input := labeled p.rewritten

theorem exact_projection {f : CNF Nat} (p : Block f) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Nat → Bool, (∀ v < p.base, b v = a v) ∧ p.rewritten.eval b = true := by
  conv_lhs => rw [p.source]
  exact projection_exact p.keep p.base p.left p.right p.oldNames p.oldPorts a

theorem exact_sat {f : CNF Nat} (p : Block f) :
    p.rewritten.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,(p.exact_projection a).mpr ⟨a,fun _ _ => rfl,h⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨b,_,model⟩ := (p.exact_projection a).mp h
    exact ⟨b,model⟩

theorem shape {f : CNF Nat} (p : Block f) : Shape p.input :=
  compiled_shape p.keep p.base p.left p.right p.width p.oldNames p.oldPorts p.unique p.bound p.budget

theorem exact_input {f : CNF Nat} (p : Block f) : HasTransversal p.input.1 ↔ f.Satisfiable :=
  (encode_exact p.rewritten).trans p.exact_sat

theorem hall_sound {f : CNF Nat} (p : Block f) {cap : Nat} {b : Bool}
    (hit : HallProbe.solve cap p.input = some b) : b = true ↔ f.Satisfiable :=
  (HallProbe.solve_exact p.shape hit).trans p.exact_input

theorem core_sound {f : CNF Nat} (p : Block f) {cap : Nat} {b : Bool}
    (hit : HallProbe.Induced.solveTrim cap p.input = some b) : b = true ↔ f.Satisfiable := by
  rw [HallProbe.Induced.solveTrim_same p.shape,← HallProbe.solve_same p.shape] at hit
  exact p.hall_sound hit

theorem normalized_core_sound {f : CNF Nat} (p : Block (ChoiceLearning.prepareThree 1 f))
    {cap : Nat} {b : Bool} (hit : HallProbe.Induced.solveTrim cap p.input = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (p.core_sound hit).trans (ChoiceLearning.prepareThree_exact 1 f)

end Block

end CanonicalResidual.Coverage.BicliqueRelay

#print axioms CanonicalResidual.Coverage.BicliqueRelay.Block.normalized_core_sound
