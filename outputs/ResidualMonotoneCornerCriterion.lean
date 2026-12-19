import ResidualMonotonePhaseCover

/-! The extremal rejecting inputs and singleton accepting inputs are an exact
test for a localized exterior-positive representation. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary

open Cslib.Logic.PL

variable {I : Type} [Fintype I]

private theorem localPart_after_localize {f : CNF Nat} {aux : Finset Nat}
    {blocks : I → Finset Nat} (i : I) (a : Nat → Bool) :
    (localPart (localize f aux blocks) aux (blocks i)).eval a = true ↔
      (localPart f aux (blocks i)).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  apply forall_congr'
  intro r
  have same : r ∈ localPart (localize f aux blocks) aux (blocks i) ↔
      r ∈ localPart f aux (blocks i) := by
    constructor
    · intro h
      obtain ⟨kept,on⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨(mem_localize.mp kept).1,on⟩
    · intro h
      obtain ⟨seen,on⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨mem_localize.mpr ⟨seen,i,h⟩,on⟩
  simp only [same]

theorem localized_corner_criterion {f : CNF Nat} {aux : Finset Nat}
    {blocks : I → Finset Nat} (positive : ExteriorPositive f aux)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) :
    RepresentsAll (localize f aux blocks) aux blocks (fun _ => true) ↔
      (∀ (q : Phase aux) i, (localPart f aux (blocks i)).eval (withPhase aux q (fun _ => false)) = false) ∧
      (∀ p : Picks blocks, ∃ q : Phase aux, ∀ i, (p i).val ∈ sideChoices f aux (blocks i) q) := by
  classical
  constructor
  · intro exact
    refine ⟨?_,?_⟩
    · intro q i
      apply Bool.eq_false_iff.mpr
      intro on
      have normPositive : ExteriorPositive (localize f aux blocks) aux :=
        fun r kept => positive r (mem_localize.mp kept).1
      have no := local_extremal_rejected normPositive exact q i
      rw [(localPart_after_localize i _).mpr on] at no
      cases no
    · intro p
      let a := gridAssign (fun _ => true) p
      have held : Holds blocks (fun _ => true) a := by
        intro i
        have hit : ∃ j, (p j).val = (p i).val := ⟨i,rfl⟩
        exact ⟨(p i).val,(p i).property,by simp [a,gridAssign,hit]⟩
      obtain ⟨q,works⟩ := (extensions_as_phases ..).mp ((exact a).mpr held)
      exact ⟨q,(singleton_product_at_phase apart p q).mp works⟩
  · rintro ⟨cuts,cover⟩ a
    constructor
    · intro ext i
      obtain ⟨q,model⟩ := (extensions_as_phases ..).mp ext
      by_contra missing
      have retained := (localize_eval ..).mp model i
      have same (v : Nat) (used : v ∈ aux ∨ v ∈ blocks i) :
          withPhase aux q a v = withPhase aux q (fun _ => false) v := by
        by_cases hidden : v ∈ aux
        · simp [withPhase,hidden]
        · have no : a v = false :=
            Bool.eq_false_iff.mpr (fun yes => missing ⟨v,used.resolve_left hidden,yes⟩)
          simp [withPhase,hidden,no]
      have impossible := (eval_localPart_congr same).mp retained
      rw [cuts q i] at impossible
      cases impossible
    · intro held
      let p : Picks blocks := fun i => ⟨(held i).choose,(held i).choose_spec.1⟩
      have chosen (i : I) : a (p i).val = true := (held i).choose_spec.2
      obtain ⟨q,works⟩ := cover p
      apply (extensions_as_phases ..).mpr
      refine ⟨q,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r used
      have atGrid := (singleton_product_at_phase apart p q).mpr works
      obtain ⟨l,seen,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp atGrid r used)
      apply (Clause.eval_eq_true_iff ..).mpr
      refine ⟨l,seen,?_⟩
      by_cases hidden : l.1 ∈ aux
      · simpa [withPhase,hidden] using on
      · have sign := positive r (mem_localize.mp used).1 l seen hidden
        have gridOn : gridAssign (fun _ => true) p l.1 = true := by simpa [withPhase,hidden,sign] using on
        have hit : ∃ j, (p j).val = l.1 := of_decide_eq_true (by simpa [gridAssign] using gridOn)
        obtain ⟨j,jEq⟩ := hit
        rw [withPhase,dite_eq_right hidden,sign,← jEq]
        exact chosen j

namespace SignedExample

def blocks : Bool → Finset Nat := fun side => if side then {2,3} else {0,1}

def raw : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],[(2,true),(3,true)]]

private theorem target_eval (a : Nat → Bool) : Holds blocks (fun _ => true) a ↔
    (a 0 = true ∨ a 1 = true) ∧ (a 2 = true ∨ a 3 = true) := by
  constructor
  · intro yes
    exact ⟨by simpa [blocks] using yes false,by simpa [blocks] using yes true⟩
  · intro yes side
    cases side
    · simpa [blocks] using yes.1
    · simpa [blocks] using yes.2

theorem raw_exact : RepresentsAll raw ∅ blocks (fun _ => true) := by
  intro a
  have condition : raw.eval a = true ↔ Holds blocks (fun _ => true) a := by
    rw [target_eval]
    cases value : a 2 <;> simp [raw,CNF.eval_cons,Clause.eval_cons,Literal.eval,value]
  constructor
  · rintro ⟨b,agrees,model⟩
    have same : b = a := funext (fun v => agrees v (by simp))
    exact condition.mp (same ▸ model)
  · intro held
    exact ⟨a,fun _ _ => rfl,condition.mpr held⟩

theorem signed_rows_can_be_necessary :
    ¬ RepresentsAll (localize raw ∅ blocks) ∅ blocks (fun _ => true) := by
  intro exact
  let a (v : Nat) := v == 2
  have reduced : localize raw ∅ blocks = [[(2,true),(3,true)]] := by decide
  have model : (localize raw ∅ blocks).eval a = true := by rw [reduced]; decide
  have impossible := (target_eval a).mp ((exact a).mp ⟨a,fun _ _ => rfl,model⟩)
  simp [a] at impossible

end SignedExample

end CanonicalResidual.WideAuxiliary.JointBoundary

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.localized_corner_criterion
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.SignedExample.signed_rows_can_be_necessary
