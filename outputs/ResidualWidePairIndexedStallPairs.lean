import ResidualWidePairIndexedStallFano

/-! A single line supplies six binary consequences in the complete plane.
Each certificate uses the same unit-preparation and binary oracle as the
existing conditional capacity branch. -/
namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure.Fano

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (candidates candidates_exact denial)
open CachedDenials (key)

set_option maxHeartbeats 0
set_option maxRecDepth 16000

def pairMarks : CNF Nat := [[(0,false),(1,false)],[(0,true),(1,true)],
  [(0,false),(2,false)],[(0,true),(2,true)],[(1,false),(2,false)],[(1,true),(2,true)]]

private theorem pair_marks_properties :
    ∀ q ∈ pairMarks, q.length = 2 ∧ key q = q ∧
      (∀ l ∈ q,l.1 ∈ full.vars) ∧ (prepare (ConditionalCapacity.residual full q)).1 = true := by
  decide +kernel

theorem full_pair_answers (q : Clause Nat) (listed : q ∈ pairMarks) :
    Capacity.inspect (ConditionalCapacity.residual full q) = some false := by
  simp [Capacity.inspect,(pair_marks_properties q listed).2.2.2]

theorem pair_marks_in_conditional (q : Clause Nat) (listed : q ∈ pairMarks) :
    q ∈ ConditionalCapacity.learned full := by
  obtain ⟨width,normal,names,_⟩ := pair_marks_properties q listed
  apply ConditionalCapacity.learned_exact.mpr
  refine ⟨candidates_exact.mpr ⟨by omega,names⟩,.inr ?_⟩
  simp [normal,ConditionalCapacity.refutes,full_pair_answers q listed]

theorem pair_marks_refute : ¬ pairMarks.Satisfiable := by
  have failed : (GuardImplicationTable.build pairMarks).1 = true := by decide +kernel
  exact (GuardImplicationTable.conflict_exact (fun r h => by
    rw [(pair_marks_properties r h).1])).mp failed

theorem punctured_same_pair_sat :
    (ConditionalCapacity.residual punctured [(0,false),(1,false)]).Satisfiable := by
  exact ⟨fun v => v < 3,by decide +kernel⟩

private theorem rejects_of_binary_consequences {f : CNF Nat} (k cap : Nat) (unsat : ¬ f.Satisfiable)
    (bad : ¬ (base (ConditionalCapacity.enrich f)).Satisfiable) :
    ConditionalCapacity.decideCNF k cap f = some false := by
  have conflict : (prepare (ConditionalCapacity.enrich f)).1 = true :=
    (GuardImplicationTable.conflict_exact (ImplicationCover.base_width _)).mpr bad
  have middle : Capacity.inspect (ConditionalCapacity.enrich f) = some false := by
    simp only [Capacity.inspect,conflict,ite_true]
  cases original : Capacity.inspect f with
  | none =>
    simp only [ConditionalCapacity.decideCNF,original,Option.orElse_none,ConditionalCapacity.afterLearn,
      middle,Option.orElse_some]
  | some b =>
    have bFalse : b = false := Bool.eq_false_iff.mpr fun yes =>
      unsat ((Capacity.inspect_exact original).mp yes)
    rw [ConditionalCapacity.decideCNF,original,bFalse]
    rfl

theorem conditional_rejects_full (k cap : Nat) : ConditionalCapacity.decideCNF k cap full = some false := by
  apply rejects_of_binary_consequences k cap full_unsat
  rintro ⟨a,model⟩
  apply pair_marks_refute
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro q used
  have listed : q ∈ ConditionalCapacity.enrich full :=
    List.mem_append_right _ (pair_marks_in_conditional q used)
  have short : q.length ≤ 2 := Nat.le_of_eq (pair_marks_properties q used).1
  exact (CNF.eval_eq_true_iff ..).mp model q
    (List.mem_filter.mpr ⟨listed,decide_eq_true short⟩)

theorem portfolio_rejects_full (k cap : Nat) : Closure.decideCNF k cap full = some false :=
  Closure.decideCNF_retains (IndexedProbing.decideCNF_retains
    (ConditionalCapacity.Feedback.decideCNF_retains (conditional_rejects_full k cap)))

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure.Fano

