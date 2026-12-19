import ResidualSemanticSupportPrivateWitnessFusionFamilyDefault

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Controls

open Cslib.Logic.PL

private def report (n : Nat) : Nat × Nat × List (Nat × Nat × Nat) :=
  -- root_state identifies this with the result of sparse preprocessing.
  let ts := initial (board (scopes n))
  let cases := (List.range (2^n)).map fun mask =>
    let jobs := selected (fun i : Fin n => mask.testBit i.val)
    let peak := (prefixes ts jobs).foldl (fun size t => max size (bits t)) 0
    (peak,(run ts jobs).length,(erasePlanned ts jobs).length)
  (2*bits ts,(PureSweep.sweep (input n)).length,cases)

/-- info: (48672, 0, [(24336, 8, 8), (25531, 7, 6), (25523, 7, 6), (26718, 6, 4)]) -/
#guard_msgs in
#eval report 2

/--
info: (101904, 0,
  [(50952, 12, 12), (52627, 11, 10), (52619, 11, 10), (54294, 10, 8), (52611, 11, 10), (54286, 10, 8), (54278, 10, 8),
    (55953, 9, 6)])
-/
#guard_msgs in
#eval report 3

theorem opposite_sign_needs_boundary :
    ¬ ∃ a : Nat → Bool, (∀ v ∈ ([1,2,3,4] : List Nat), a v = false) ∧
      Clause.eval a [(1,true),(3,true),(5,true)] = true ∧
      Clause.eval a [(2,true),(4,true),(5,false)] = true := by
  rintro ⟨a,boundary,left,right⟩
  have h₁ := boundary 1 (by simp)
  have h₂ := boundary 2 (by simp)
  have h₃ := boundary 3 (by simp)
  have h₄ := boundary 4 (by simp)
  simp [Clause.eval,Literal.eval,h₁,h₃] at left
  simp [Clause.eval,Literal.eval,h₂,h₄,left] at right

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Controls
