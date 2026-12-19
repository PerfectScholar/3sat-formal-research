import ResidualMaskRupChunks
import Mathlib.Data.List.Forall2

/-! Earlier stronger premises preserve a successful ordered RUP trace. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.RupSubsumption

open MaskRup

def Subsumes (strong weak : Mask) : Prop := ∀ l, contains strong l → contains weak l

def testSubsumes (strong weak : Mask) : Bool :=
  ((strong.positive &&& weak.positive) == strong.positive) &&
    ((strong.negative &&& weak.negative) == strong.negative)

private theorem land_eq_iff (p q : Nat) :
    (p &&& q) = p ↔ ∀ i, p.testBit i = true → q.testBit i = true := by
  constructor
  · intro eq i tagged
    have bit := congrArg (fun n => n.testBit i) eq
    simpa [Nat.testBit_land,tagged] using bit
  · intro subset
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    cases bit : p.testBit i
    · rfl
    · simp [subset i bit]

theorem testSubsumes_iff {strong weak : Mask} :
    testSubsumes strong weak = true ↔ Subsumes strong weak := by
  simp only [testSubsumes,Bool.and_eq_true,beq_iff_eq,land_eq_iff]
  constructor
  · intro h l on
    rcases l with ⟨i,b⟩
    cases b
    · exact h.2 i on
    · exact h.1 i on
  · intro h
    exact ⟨fun i => h (i,true),fun i => h (i,false)⟩

private theorem of_subsumes_zero {m : Mask} (subset : Subsumes m zero) : m = zero := by
  apply equal_of_contains
  intro l
  exact ⟨subset l,fun used => (not_contains_zero l used).elim⟩

private theorem subsumes_singleton {m : Mask} {pivot : KernelRup.Lit}
    (subset : Subsumes m (singleton pivot)) : m = zero ∨ m = singleton pivot := by
  classical
  by_cases has : contains m pivot
  · right
    apply equal_of_contains
    intro l
    exact ⟨subset l,fun member => (contains_singleton.mp member).symm ▸ has⟩
  · left
    apply of_subsumes_zero
    intro l used
    have same := contains_singleton.mp (subset l used)
    exact (has (same ▸ used)).elim

theorem surviving_subsumes {oldFacts newFacts old new : Mask}
    (facts : Subsumes oldFacts newFacts) (row : Subsumes new old) :
    Subsumes (surviving newFacts new) (surviving oldFacts old) := by
  intro l used
  obtain ⟨inRow,notRemoved⟩ := contains_subtract.mp used
  apply contains_subtract.mpr
  refine ⟨row l inRow,?_⟩
  intro removed
  exact notRemoved (contains_flip.mpr (facts _ (contains_flip.mp removed)))

theorem propagate_with_subsuming_hints {new old : List Mask}
    (hints : List.Forall₂ Subsumes new old) {oldFacts newFacts : Mask}
    (facts : Subsumes oldFacts newFacts)
    (passes : propagate oldFacts old = true) : propagate newFacts new = true := by
  induction hints generalizing oldFacts newFacts with
  | nil => simp [propagate] at passes
  | @cons strong weak newRest oldRest row rest ih =>
    let before := surviving oldFacts weak
    let after := surviving newFacts strong
    have subset : Subsumes after before := surviving_subsumes facts row
    change (if before = zero then true else
        if isUnit before then propagate (union before oldFacts) oldRest else false) = true at passes
    change (if after = zero then true else
        if isUnit after then propagate (union after newFacts) newRest else false) = true
    by_cases empty : before = zero
    · have zeroAfter : after = zero := of_subsumes_zero (empty ▸ subset)
      simp [zeroAfter]
    · have unit : isUnit before = true := by
        by_contra failed
        simp [empty,failed] at passes
      obtain ⟨pivot,shape⟩ := isUnit_iff.mp unit
      rcases subsumes_singleton (shape ▸ subset) with early | same
      · simp [early]
      · have keep : after = before := same.trans shape.symm
        have earlierPass : propagate (union before oldFacts) oldRest = true := by
          simpa [empty,unit] using passes
        have enlarged : Subsumes (union before oldFacts) (union before newFacts) := by
          intro l used
          exact contains_union.mpr ((contains_union.mp used).imp id (facts l))
        simpa [keep,empty,unit] using ih enlarged earlierPass

theorem check_with_subsuming_hints {target weaker : Mask} {new old : List Mask}
    (targetIncluded : Subsumes target weaker) (hints : List.Forall₂ Subsumes new old)
    (passes : check target old = true) : check weaker new = true := by
  apply propagate_with_subsuming_hints hints _ passes
  intro l used
  exact contains_flip.mpr (targetIncluded _ (contains_flip.mp used))

theorem subsumes_holds {a : Nat → Bool} {strong weak : Mask} (subset : Subsumes strong weak)
    (onStrong : Holds a strong) : Holds a weak := by
  obtain ⟨l,used,yes⟩ := onStrong
  exact ⟨l,subset l used,yes⟩

theorem checkStep_with_representatives {db : Database} {index : Nat} {refs : List Nat}
    (rep : Nat → Nat) (earlier : ∀ j ∈ refs, rep j ≤ j)
    (reused : ∀ j ∈ refs, Subsumes (db (rep j)) (db j))
    (passes : checkStep db index refs = true) : checkStep db index (refs.map rep) = true := by
  obtain ⟨order,rup⟩ := Bool.and_eq_true_iff.mp passes
  have pointwise : ∀ (labels : List Nat), (∀ j ∈ labels, Subsumes (db (rep j)) (db j)) →
      List.Forall₂ Subsumes ((labels.map rep).map db) (labels.map db) := by
    intro labels
    induction labels with
    | nil => intro _; exact .nil
    | cons j tail ih =>
      intro valid
      exact .cons (valid j List.mem_cons_self) (ih (fun id used => valid id (List.mem_cons_of_mem _ used)))
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,?_⟩
  · intro id used
    obtain ⟨j,seen,rfl⟩ := List.mem_map.mp used
    exact decide_eq_true (Nat.lt_of_le_of_lt (earlier j seen) (of_decide_eq_true (List.all_eq_true.mp order j seen)))
  · exact check_with_subsuming_hints (fun _ seen => seen) (pointwise refs reused) rup

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.RupSubsumption

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.RupSubsumption.check_with_subsuming_hints
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.RupSubsumption.checkStep_with_representatives
