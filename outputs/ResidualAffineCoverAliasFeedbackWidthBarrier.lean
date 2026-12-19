import ResidualAffineCoverAliasFeedbackSaturationWidth
import ResidualSemanticSupportExpander

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open Finset

set_option maxRecDepth 9500
set_option maxHeartbeats 1500000

private def nameRead {A : Type*} [DecidableEq A] (decode : Nat → A) (n : Nat) : Read A where
  scope := {decode n}
  bit a := a (decode n)
  equalOn agree := agree _ (mem_singleton_self _)

private theorem fact_same {A : Type*} {p q : Fact A}
    (scope : p.scope = q.scope) (holds : p.holds = q.holds) : p = q := by
  cases p
  cases q
  cases scope
  cases holds
  rfl

private theorem pull_clause {A : Type*} [DecidableEq A] {encode : A → Nat} {decode : Nat → A}
    (inverse : Function.LeftInverse decode encode) (r : Clause A) :
    pull (nameRead decode) (clauseFact (r.relabel encode)) = clauseFact r := by
  apply fact_same
  · ext v
    simp only [pull,nameRead,clauseFact,clauseScope,mem_biUnion,mem_singleton,List.mem_toFinset]
    constructor
    · rintro ⟨n,fromRow,same⟩
      obtain ⟨l,seen,rfl⟩ := List.mem_map.mp fromRow
      obtain ⟨old,present,rfl⟩ := List.mem_map.mp seen
      change v = decode (encode old.1) at same
      exact List.mem_map.mpr ⟨old,present,by simpa only [inverse old.1] using same.symm⟩
    · intro inScope
      obtain ⟨l,seen,rfl⟩ := List.mem_map.mp inScope
      refine ⟨encode l.1,?_,(inverse l.1).symm⟩
      exact List.mem_map_of_mem (f := Prod.fst) (List.mem_map_of_mem (f := fun q : Literal A => (encode q.1,q.2)) seen)
  · funext a
    change ((r.relabel encode).eval (a ∘ decode) = true) = (r.eval a = true)
    rw [Clause.eval_relabel]
    exact congrArg (fun v => r.eval v = true) (funext fun x => congrArg a (inverse x))

private theorem pull_proof {A : Type*} [DecidableEq A] {encode : A → Nat} {decode : Nat → A}
    (inverse : Function.LeftInverse decode encode) {f : CNF A} {p : Fact Nat}
    (proof : Derivation (ClauseInputs (f.relabel encode)) 4 6 p) :
    Derivation (ClauseInputs f) 4 6 (pull (nameRead decode) p) := by
  have thin (x : Nat) : ((nameRead decode x).scope).card ≤ 1 := by simp [nameRead]
  induction proof with
  | input source width =>
    obtain ⟨r,hr,rfl⟩ := source
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have fits := pull_width (read := nameRead decode) width thin
    rw [pull_clause inverse] at fits ⊢
    exact .input ⟨s,hs,rfl⟩ (by simpa using fits)
  | infer premises arity width _ valid previous =>
    refine .infer (premises.map (pull (nameRead decode))) (by simpa using arity)
      (by simpa using pull_width (read := nameRead decode) width thin) ?_ ?_
    · intro q used
      obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp used
      exact previous raw hr
    · intro a models
      exact valid (readAssignment (nameRead decode) a)
        (fun raw hr => models (pull (nameRead decode) raw) (List.mem_map_of_mem hr))

theorem expander_inputs_missed (n : Nat) (large : 21600000 < n) :
    ∃ f : CNF Nat,(∀ r ∈ f,r.length ≤ 3) ∧ ¬ f.Satisfiable ∧
      f.length ≤ n*2^120*120 ∧ reject f = false ∧ rejectAfterEarlierClose f = false := by
  obtain ⟨m,_,hard,good,unsat,_,shape,size,_,widthFloor⟩ := exists_ternary_pair n (by omega)
  let A := Fin m ⊕ (Nat × Nat)
  let code : A → Nat := Encodable.encode
  let _ : Nonempty A := ⟨Sum.inr (0,0)⟩
  let decode : Nat → A := Function.invFun code
  have inverse : Function.LeftInverse decode code := Function.leftInverse_invFun Encodable.encode_injective
  let f := hard.relabel code
  have wide : ∀ r ∈ f,r.length ≤ 3 := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    simpa [Clause.relabel] using shape s (List.mem_append_left good hs)
  have bad : ¬ f.Satisfiable := by
    rintro ⟨a,yes⟩
    exact unsat ⟨a ∘ code,by simpa [f] using yes⟩
  have cannot (proof : Derivation (ClauseInputs f) 4 6 (clauseFact [])) : False := by
    have carried := pull_proof inverse proof
    have never (a : A → Bool) : ¬ (pull (nameRead decode) (clauseFact [])).holds a := by
      change ¬ Clause.eval (readAssignment (nameRead decode) a) [] = true
      simp
    have lower := widthFloor 4 6 _ carried never
    have cap : (4+1)*max 1 (720000*6) = 21600000 := by decide
    rw [cap] at lower
    exact (Nat.not_le_of_gt large) lower
  have count : f.length ≤ n*2^120*120 := by simpa [f,CNF.relabel] using size
  exact ⟨f,wide,bad,count,Bool.eq_false_iff.mpr (fun yes => cannot (reject_has_bounded_proof wide yes)),
    Bool.eq_false_iff.mpr (fun yes => cannot (rejectAfterEarlierClose_has_bounded_proof wide yes))⟩

theorem exact_feedback_has_unsatisfiable_misses :
    ∃ f : CNF Nat,(∀ r ∈ f,r.length ≤ 3) ∧ ¬ f.Satisfiable ∧
      reject f = false ∧ rejectAfterEarlierClose f = false := by
  obtain ⟨f,wide,bad,_,first,second⟩ := expander_inputs_missed 21600001 (by decide)
  exact ⟨f,wide,bad,first,second⟩

theorem unsatisfiable_joint_fixed_point :
    ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 3) ∧ ¬ g.Satisfiable ∧ advance g = g ∧ reject g = false := by
  obtain ⟨f,width,unsat,open_,_⟩ := exact_feedback_has_unsatisfiable_misses
  have keepWidth : ∀ r ∈ close f,r.length ≤ 3 := by
    rw [close_iterate]
    exact iterate_width f (quota f) 3 le_rfl width
  have fixed := close_fixed f
  have again : close (close f) = close f := by
    rw [close_iterate (close f),Function.iterate_fixed fixed]
  refine ⟨close f,keepWidth,?_,fixed,?_⟩
  · rintro ⟨a,model⟩
    exact unsat ⟨a,(close_eval f a).symm.trans model⟩
  · unfold reject
    rw [again]
    exact open_

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback
