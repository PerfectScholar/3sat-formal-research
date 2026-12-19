import ResidualMonotoneSynthesis

/-! An admissible choice table yields a model of the emitted synthesis formula. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

open Cslib.Logic.PL

structure ValidTable (k : Nat) (offer : Nat → Nat → Bool) (take : Row → Bool) : Prop where
  cover : ∀ i ∈ positions false, ∀ j ∈ positions true,
    ∃ q ∈ phases k, offer i q = true ∧ offer j q = true
  pinLeft : offer 0 0 = true
  pinRight : offer 6 0 = true
  cap : ∀ side q, q ∈ phases k → ∀ p ∈ combinations 3 (positions side),
    ∃ i ∈ p, offer i q = false
  gate : ∀ side r, r ∈ rows k side → ∀ q ∈ phases k, r.activeAt q = true →
    ∀ i ∈ positions side, i ∉ r.exterior → take r = true → offer i q = false
  reject : ∀ side q, q ∈ phases k → ∃ r ∈ rows k side, r.activeAt q = true ∧ take r = true

def tableAssignment (offer : Nat → Nat → Bool) (take : Row → Bool) : Atom → Bool
  | .offered i q => offer i q
  | .witness i j q => offer i q && offer j q
  | .take r => take r

theorem satisfies_of_table {k : Nat} {offer : Nat → Nat → Bool} {take : Row → Bool}
    (ok : ValidTable k offer take) : (formula k).eval (tableAssignment offer take) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  simp only [formula,List.mem_append] at used
  rcases used with ((((covered | pinned) | capped) | gated) | rejected)
  · obtain ⟨i,iPos,inI⟩ := List.mem_flatMap.mp covered
    obtain ⟨j,jPos,inJ⟩ := List.mem_flatMap.mp inI
    rcases List.mem_append.mp inJ with implication | choice
    · obtain ⟨q,_,inQ⟩ := List.mem_flatMap.mp implication
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inQ
      rcases inQ with rfl | rfl <;>
        cases leftBit : offer i q <;> cases rightBit : offer j q <;>
        simp [Clause.eval_cons,Literal.eval,tableAssignment,leftBit,rightBit]
    · have same := List.mem_singleton.mp choice
      subst c
      obtain ⟨q,within,onI,onJ⟩ := ok.cover i iPos j jPos
      exact (Clause.eval_eq_true_iff ..).mpr
        ⟨(.witness i j q,true),List.mem_map_of_mem within,by simp [tableAssignment,onI,onJ]⟩
  · simp only [pinnedClauses,List.mem_cons,List.not_mem_nil,or_false] at pinned
    rcases pinned with rfl | rfl <;>
      simp [Clause.eval_cons,Literal.eval,tableAssignment,ok.pinLeft,ok.pinRight]
  · obtain ⟨side,_,there⟩ := List.mem_flatMap.mp capped
    obtain ⟨q,within,known⟩ := List.mem_flatMap.mp there
    obtain ⟨p,inP,rfl⟩ := List.mem_map.mp known
    obtain ⟨i,used,off⟩ := ok.cap side q within p inP
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(.offered i q,false),List.mem_map_of_mem used,off⟩
  · obtain ⟨side,_,onSide⟩ := List.mem_flatMap.mp gated
    obtain ⟨r,inR,onRow⟩ := List.mem_flatMap.mp onSide
    obtain ⟨q,seen,onPhase⟩ := List.mem_flatMap.mp onRow
    obtain ⟨i,inI,rfl⟩ := List.mem_map.mp onPhase
    obtain ⟨within,active⟩ := List.mem_filter.mp seen
    obtain ⟨iPos,absent⟩ := List.mem_filter.mp inI
    by_cases selected : take r = true
    · have off := ok.gate side r inR q within active i iPos (of_decide_eq_true absent) selected
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(.offered i q,false),by simp,off⟩
    · exact (Clause.eval_eq_true_iff ..).mpr
        ⟨(.take r,false),by simp,Bool.eq_false_iff.mpr selected⟩
  · obtain ⟨side,_,onSide⟩ := List.mem_flatMap.mp rejected
    obtain ⟨q,within,rfl⟩ := List.mem_map.mp onSide
    obtain ⟨r,inR,active,selected⟩ := ok.reject side q within
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(.take r,true),List.mem_map_of_mem (List.mem_filter.mpr ⟨inR,active⟩),selected⟩

theorem formula_sat_of_table {k : Nat} {offer : Nat → Nat → Bool} {take : Row → Bool}
    (ok : ValidTable k offer take) : (formula k).Satisfiable :=
  ⟨tableAssignment offer take,satisfies_of_table ok⟩

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.formula_sat_of_table
