import ResidualSharedXORBinaryCoverNative
import ResidualAffineScopedImage

/-! Flipping one sign loses joint coverage while preserving the three original loads. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryCover.Examples

open Cslib.Logic.PL Cslib.Complexity
open PrivateXORProjection (Loads)
open BoundaryStates (Fits)

private def ls : Loads := ([(0,true)],[(1,true),(2,true)],[(3,true),(4,true)])

private def base (joint : Bool) : CNF Nat :=
  [[(0,false),(1,true)],[(0,false),(3,true)],[(2,true),(4,joint)]]

private def fixture (joint : Bool) : State := (([],base joint),[ls])

private def links : CNF Nat :=
  [[(10,false),(0,true)],[(11,false),(1,true)],[(11,false),(2,true)],
    [(12,false),(3,true)],[(12,false),(4,true)]]

private def raw (joint : Bool) : CNF Nat :=
  AffineCertificate.rows (10,11,12,true) ++ links ++ base joint

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

private theorem narrow (joint : Bool) : Wide (base joint) := by
  cases joint <;> decide +kernel

private theorem scopes (joint : Bool) {t : Clause Nat} (ht : t ∈ terms ls) :
    signedScope (alphabet (fixture joint)) t := alphabet_scope (by simp [fixture]) ht

private theorem coverage : covered (relation (fixture true),(ls.1,ls.2.1,ls.2.2)) = true := by
  apply (covered_exact (narrow true) (scopes true (by simp [terms,ls]))
    (scopes true (by simp [terms,ls])) (scopes true (by simp [terms,ls]))).mpr
  intro a model chosen
  have hp : a 0 = true := chosen (0,true) (by simp [ls])
  have facts : a 1 = true ∧ a 3 = true ∧ (a 2 = true ∨ a 4 = true) := by
    simpa [base,CNF.eval_cons,Clause.eval_cons,Literal.eval,hp,Bool.and_eq_true,Bool.or_eq_true] using model
  rcases facts.2.2 with b | c
  · left
    simp [ls,Fits,facts.1,b]
  · right
    simp [ls,Fits,facts.2.1,c]

theorem two_terms_cover_without_single_dominance :
    covered (relation (fixture true),ls) = true ∧
    ∃ a b : Nat → Bool,
      (base true).eval a = true ∧ ls.1.all (Literal.eval a) = true ∧ ls.2.1.all (Literal.eval a) = false ∧
      (base true).eval b = true ∧ ls.1.all (Literal.eval b) = true ∧ ls.2.2.all (Literal.eval b) = false := by
  refine ⟨coverage,fun i => i != 2,fun i => i != 4,?_⟩
  decide +kernel

private def assignment (yes : List Nat) : Nat → Bool := fun i => yes.contains i

private theorem no_first : covered (relation (fixture false),(ls.1,ls.2.1,ls.2.2)) = false := by
  apply (uncovered_exact (narrow false) (scopes false (by simp [terms,ls]))
    (scopes false (by simp [terms,ls])) (scopes false (by simp [terms,ls]))).mpr
  refine ⟨assignment [0,1,3],by decide +kernel,?_,?_,?_⟩ <;> simp [Fits,assignment,ls]

private theorem no_second : covered (relation (fixture false),(ls.2.1,ls.1,ls.2.2)) = false := by
  apply (uncovered_exact (narrow false) (scopes false (by simp [terms,ls]))
    (scopes false (by simp [terms,ls])) (scopes false (by simp [terms,ls]))).mpr
  refine ⟨assignment [1,2],by decide +kernel,?_,?_,?_⟩ <;> simp [Fits,assignment,ls]

private theorem no_third : covered (relation (fixture false),(ls.2.2,ls.1,ls.2.1)) = false := by
  apply (uncovered_exact (narrow false) (scopes false (by simp [terms,ls]))
    (scopes false (by simp [terms,ls])) (scopes false (by simp [terms,ls]))).mpr
  refine ⟨assignment [2,3,4],by decide +kernel,?_,?_,?_⟩ <;> simp [Fits,assignment,ls]

theorem compaction_distinguishes_twins :
    (compact (fixture true)).2 = [(ls.2.1,ls.2.2,ls.2.1)] ∧ (compact (fixture false)).2 = [ls] := by
  change [trimLoad (relation (fixture true),ls)] = _ ∧ [trimLoad (relation (fixture false),ls)] = _
  constructor
  · simp only [trimLoad,coverage,ite_true]
  · simp only [trimLoad,no_first,no_second,no_third,Bool.false_eq_true,ite_false]

theorem original_solver_declines_both (joint : Bool) : Binary.solve (fixture joint) = none := by
  cases joint <;> decide +kernel

theorem shared_table_resolves_one :
    solve (fixture true) = some true ∧ solve (fixture false) = none := by
  have positive : compact (fixture true) = (([],base true),[(ls.2.1,ls.2.2,ls.2.1)]) :=
    Prod.ext rfl compaction_distinguishes_twins.1
  have negative : compact (fixture false) = fixture false :=
    Prod.ext rfl compaction_distinguishes_twins.2
  have wf (joint : Bool) : wideCheck (fixture joint).1.2 = true :=
    (wideCheck_exact _).mpr (narrow joint)
  constructor
  · simp only [solve,wf,ite_true,positive]
    decide +kernel
  · simp only [solve,wf,ite_true,negative,original_solver_declines_both]

private theorem raw_extracts_to_twins (joint : Bool) :
    normalize (uniqueRows (AffineScopedShortening.prepare (raw joint)).2) = fixture joint := by
  let gs : List AffineCertificate.Gate := [(10,11,12,true)]
  let body := links ++ base joint
  have short : ∀ r ∈ body, r.length ≤ 2 := by cases joint <;> decide +kernel
  have clean : ∀ r ∈ body, SignedPropagationSubstitution.tautology r = false := by
    cases joint <;> decide +kernel
  have extracted : (AffineScopedShortening.prepare (raw joint)).2 = (AffineScopedImage.repeated gs,body) :=
    Prod.ext (AffineScopedImage.extract_reify gs body short) (AffineScopedImage.body_reify gs body short clean)
  rw [extracted]
  cases joint <;> rfl

theorem raw_resolves_one : run (raw true) = some true ∧ run (raw false) = none := by
  simpa only [run,solveQuery,raw_extracts_to_twins] using shared_table_resolves_one

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryCover.Examples
