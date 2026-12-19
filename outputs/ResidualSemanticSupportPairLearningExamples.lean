import ResidualSemanticSupportPairLearningNative

namespace CanonicalResidual.SemanticSupport.PairLearning

open Cslib.Logic.PL ProjectionWidth

private def bridge : Clause Nat := [(2,false),(3,true)]

private def rows : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(0,false),(1,true),(3,false)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(3,false)]]

private def needsTwo : CNF Nat := bridge :: rows

private def learned : CNF Nat := advance 1 needsTwo

set_option maxHeartbeats 1500000 in
theorem pair_joins_distinct_ternary_rows :
    BinaryQuotient.advance 1 needsTwo = needsTwo ∧
    BinaryAffine.accepted (BinaryAffine.setup needsTwo) [(0,false),(1,true)] = false ∧
    BinaryAffine.accepted (BinaryAffine.setup needsTwo) [(0,true),(1,false)] = false ∧
    [(0,false),(1,true)] ∈ fresh needsTwo ∧ [(0,true),(1,false)] ∈ fresh needsTwo ∧
    (fresh rows).isEmpty = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem two_learned_clauses_expose_equality :
    learned.numVars = 4 ∧ (BinaryQuotient.edges learned).length = 1 ∧
    advance 1 learned = [bridge] := by decide +kernel

private def needsThree : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,true),(2,false),(3,false)]]

set_option maxHeartbeats 1500000 in
theorem three_row_obstruction : advance 1 needsThree = needsThree ∧ fresh needsThree = [] := by decide +kernel

theorem three_rows_entail_binary (a : Nat → Bool) (model : needsThree.eval a = true) :
    Clause.eval a [(0,true),(1,true)] = true := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp_all [needsThree,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem three_rows_no_two_witnesses :
    ¬ ∃ p ∈ needsThree, ∃ q ∈ needsThree, ∀ a : Nat → Bool,
      p.eval a = true → q.eval a = true → Clause.eval a [(0,true),(1,true)] = true := by
  rintro ⟨p,hp,q,hq,valid⟩
  have scope : ([(0,true),(1,true)] : Clause Nat) ⊆ BinaryAffine.boundary needsThree := by decide +kernel
  have hit : [(0,true),(1,true)] ∈ fresh needsThree := fresh_exact.mpr
    ⟨by decide,scope,⟨fun _ => false,rfl,rfl⟩,p,hp,q,hq,fun a _ => valid a⟩
  rw [three_row_obstruction.2] at hit
  exact List.not_mem_nil hit

end CanonicalResidual.SemanticSupport.PairLearning
