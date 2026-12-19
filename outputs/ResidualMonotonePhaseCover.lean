import ResidualMonotoneLocalize

/-! At a fixed auxiliary assignment, the positive singleton choices factor by block.
Every block has a violated source clause that bounds those choices. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary

open Cslib.Logic.PL
open CriticalCore (outer)

variable {I : Type}

def withPhase (aux : Finset Nat) (q : Phase aux) (a : Nat → Bool) (v : Nat) : Bool :=
  if hv : v ∈ aux then q ⟨v,hv⟩ else a v

def sideChoices (f : CNF Nat) (aux block : Finset Nat) (q : Phase aux) : Finset Nat :=
  block.filter fun v => (localPart f aux block).eval (withPhase aux q (fun w => w == v))

theorem eval_localPart_congr {f : CNF Nat} {aux block : Finset Nat} {a b : Nat → Bool}
    (same : ∀ v, v ∈ aux ∨ v ∈ block → a v = b v) :
    (localPart f aux block).eval a = true ↔ (localPart f aux block).eval b = true := by
  have move (a b : Nat → Bool) (same : ∀ v, v ∈ aux ∨ v ∈ block → a v = b v)
      (model : (localPart f aux block).eval a = true) : (localPart f aux block).eval b = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨l,inRow,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
    have localRow := isLocalRow_iff.mp (List.mem_filter.mp used).2
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,(same _ (localRow _ inRow)).symm.trans on⟩
  exact ⟨move a b same,move b a (fun v used => (same v used).symm)⟩

theorem extensions_as_phases (f : CNF Nat) (aux : Finset Nat) (a : Nat → Bool) :
    ExtendsBy f aux a ↔ ∃ q : Phase aux, f.eval (withPhase aux q a) = true := by
  constructor
  · rintro ⟨b,agrees,model⟩
    let q : Phase aux := fun v => b v.val
    have same : withPhase aux q a = b := by
      funext v
      by_cases inside : v ∈ aux
      · simp [withPhase,q,inside]
      · simp [withPhase,inside,agrees v inside]
    exact ⟨q,same.symm ▸ model⟩
  · rintro ⟨q,model⟩
    exact ⟨withPhase aux q a,fun v outside => by simp [withPhase,outside],model⟩

variable [Fintype I]

theorem singleton_product_at_phase {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (p : Picks blocks) (q : Phase aux) :
    (localize f aux blocks).eval (withPhase aux q (gridAssign (fun _ => true) p)) = true ↔
      ∀ i, (p i).val ∈ sideChoices f aux (blocks i) q := by
  classical
  rw [localize_eval]
  apply forall_congr'
  intro i
  rw [sideChoices,Finset.mem_filter]
  simp only [(p i).property,true_and]
  apply eval_localPart_congr
  intro v visible
  by_cases hidden : v ∈ aux
  · simp [withPhase,hidden]
  · have present : v ∈ blocks i := visible.resolve_left hidden
    by_cases chosen : v = (p i).val
    · have hit : ∃ j, (p j).val = v := ⟨i,chosen.symm⟩
      have gridOn : gridAssign (fun _ => true) p v = true := by simp [gridAssign,hit]
      simp only [withPhase,dite_eq_right hidden,gridOn]
      exact (beq_iff_eq.mpr chosen).symm
    · have miss : ¬ ∃ j, (p j).val = v := by
        rintro ⟨j,same⟩
        by_cases ji : j = i
        · subst j
          exact chosen same.symm
        · exact Finset.disjoint_left.mp (apart ji) (same ▸ (p j).property) present
      simp [withPhase,hidden,gridAssign,chosen,miss]

theorem monotone_phase_product_cover {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux blocks (fun _ => true))
    (nonempty : ∀ i, (blocks i).Nonempty)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) (p : Picks blocks) :
    ∃ q : Phase aux, ∀ i, (p i).val ∈ sideChoices f aux (blocks i) q := by
  let a := gridAssign (fun _ => true) p
  have holds : Holds blocks (fun _ => true) a := by
    intro i
    have hit : ∃ j, (p j).val = (p i).val := ⟨i,rfl⟩
    exact ⟨(p i).val,(p i).property,by simp [a,gridAssign,hit]⟩
  have ext := (localize_exact positive exact nonempty apart a).mpr holds
  obtain ⟨q,works⟩ := (extensions_as_phases ..).mp ext
  exact ⟨q,(singleton_product_at_phase apart p q).mp works⟩

omit [Fintype I] in
theorem local_refuting_row {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux blocks (fun _ => true))
    (q : Phase aux) (i : I) :
    ∃ r ∈ localPart f aux (blocks i),
      (∀ l ∈ r, ∀ h : l.1 ∈ aux, q ⟨l.1,h⟩ ≠ l.2) ∧
      ∀ v ∈ sideChoices f aux (blocks i) q, (v,true) ∈ r := by
  classical
  let a (v : Nat) := decide (v ∉ blocks i)
  let b := withPhase aux q a
  have rejected : ¬ Holds blocks (fun _ => true) a := by
    intro held
    obtain ⟨v,present,on⟩ := held i
    simp [a,present] at on
  have noModel : f.eval b ≠ true :=
    fun yes => rejected ((exact a).mp ((extensions_as_phases ..).mpr ⟨q,yes⟩))
  change ¬ (f.eval b = true) at noModel
  rw [CNF.eval_eq_true_iff] at noModel
  push Not at noModel
  obtain ⟨r,used,off⟩ := noModel
  have litBad (l : Literal Nat) (seen : l ∈ r) : b l.1 ≠ l.2 :=
    fun yes => off ((Clause.eval_eq_true_iff ..).mpr ⟨l,seen,yes⟩)
  have fits : isLocalRow aux (blocks i) r = true := by
    apply isLocalRow_iff.mpr
    intro l seen
    by_cases hidden : l.1 ∈ aux
    · exact Or.inl hidden
    · apply Or.inr
      by_contra absent
      exact litBad l seen (by simp [b,withPhase,hidden,a,absent,positive r used l seen hidden])
  refine ⟨r,List.mem_filter.mpr ⟨used,fits⟩,?_,?_⟩
  · intro l seen hidden
    simpa [b,withPhase,hidden] using litBad l seen
  · intro v allowed
    obtain ⟨_,on⟩ := Finset.mem_filter.mp allowed
    obtain ⟨l,seen,litOn⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp on r (List.mem_filter.mpr ⟨used,fits⟩))
    have outside : l.1 ∉ aux := by
      intro hidden
      apply litBad l seen
      have same : b l.1 = withPhase aux q (fun w => w == v) l.1 := by simp [b,withPhase,hidden]
      exact same.trans litOn
    have pos := positive r used l seen outside
    have name : l.1 = v := by simpa [withPhase,outside,pos] using litOn
    have matchLit : l = (v,true) := Prod.ext name pos
    exact matchLit ▸ seen

omit [Fintype I] in
theorem local_extremal_rejected {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux blocks (fun _ => true))
    (q : Phase aux) (i : I) :
    (localPart f aux (blocks i)).eval (withPhase aux q (fun _ => false)) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨r,here,off,_⟩ := local_refuting_row positive exact q i
  obtain ⟨l,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp accepted r here)
  by_cases hidden : l.1 ∈ aux
  · exact off l seen hidden (by simpa [withPhase,hidden] using yes)
  · have pos := positive r (List.mem_filter.mp here).1 l seen hidden
    simp [withPhase,hidden,pos] at yes

end CanonicalResidual.WideAuxiliary.JointBoundary

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.singleton_product_at_phase
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.monotone_phase_product_cover
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.local_refuting_row
