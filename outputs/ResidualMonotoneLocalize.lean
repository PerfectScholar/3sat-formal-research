import ResidualJointBoundaryCount

/-! A positive exterior representation of a conjunction of disjoint disjunctions
can discard every clause that crosses the exterior blocks. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary

open Cslib.Logic.PL

variable {I : Type}

def ExteriorPositive (f : CNF Nat) (aux : Finset Nat) : Prop :=
  ∀ r ∈ f, ∀ l ∈ r, l.1 ∉ aux → l.2 = true

def isLocalRow (aux : Finset Nat) (block : Finset Nat) (r : Clause Nat) : Bool :=
  r.all fun l => decide (l.1 ∈ aux ∨ l.1 ∈ block)

theorem isLocalRow_iff {aux block : Finset Nat} {r : Clause Nat} :
    isLocalRow aux block r = true ↔ ∀ l ∈ r, l.1 ∈ aux ∨ l.1 ∈ block := by
  simp [isLocalRow,List.all_eq_true]

def localPart (f : CNF Nat) (aux block : Finset Nat) : CNF Nat :=
  f.filter (isLocalRow aux block)

def localize [Fintype I] (f : CNF Nat) (aux : Finset Nat) (blocks : I → Finset Nat) : CNF Nat :=
  f.filter fun r => decide (∃ i, isLocalRow aux (blocks i) r = true)

theorem mem_localize [Fintype I] {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    {r : Clause Nat} : r ∈ localize f aux blocks ↔ r ∈ f ∧ ∃ i, r ∈ localPart f aux (blocks i) := by
  simp only [localize,localPart,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨used,i,fits⟩
    exact ⟨used,i,used,fits⟩
  · rintro ⟨used,i,_,fits⟩
    exact ⟨used,i,fits⟩

theorem localize_eval [Fintype I] (f : CNF Nat) (aux : Finset Nat) (blocks : I → Finset Nat)
    (a : Nat → Bool) :
    (localize f aux blocks).eval a = true ↔ ∀ i, (localPart f aux (blocks i)).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro model i r used
    exact model r (mem_localize.mpr ⟨(List.mem_filter.mp used).1,i,used⟩)
  · intro each r used
    obtain ⟨_,i,inPart⟩ := mem_localize.mp used
    exact each i r inPart

theorem localize_exact [Fintype I] {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    (positive : ExteriorPositive f aux)
    (exact : RepresentsAll f aux blocks (fun _ => true))
    (nonempty : ∀ i, (blocks i).Nonempty)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) :
    RepresentsAll (localize f aux blocks) aux blocks (fun _ => true) := by
  classical
  intro a
  constructor
  · rintro ⟨b,agrees,model⟩
    intro i
    by_contra notHit
    let c (v : Nat) := if v ∈ aux ∨ v ∈ blocks i then b v else true
    have outside := boundary_disjoint_aux exact nonempty apart i
    have notHeld : ¬ Holds blocks (fun _ => true) c := by
      intro held
      obtain ⟨v,here,on⟩ := held i
      have hv : v ∉ aux := fun hidden => Finset.disjoint_left.mp outside here hidden
      exact notHit ⟨v,here,(agrees v hv).symm.trans (by simpa [c,here] using on)⟩
    apply notHeld
    apply (exact c).mp
    refine ⟨c,fun _ _ => rfl,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    by_cases isPart : isLocalRow aux (blocks i) r = true
    · have hit := (CNF.eval_eq_true_iff ..).mp model r
        (mem_localize.mpr ⟨used,i,List.mem_filter.mpr ⟨used,isPart⟩⟩)
      obtain ⟨l,inRow,on⟩ := (Clause.eval_eq_true_iff ..).mp hit
      have named := isLocalRow_iff.mp isPart l inRow
      have same : c l.1 = b l.1 := by
        dsimp only [c]
        split
        · rfl
        · contradiction
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,same.trans on⟩
    · have split : ¬ ∀ l ∈ r, l.1 ∈ aux ∨ l.1 ∈ blocks i := isPart ∘ isLocalRow_iff.mpr
      push Not at split
      obtain ⟨l,here,noAux,noBlock⟩ := split
      have on := positive r used l here noAux
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,here,by simp [c,noAux,noBlock,on]⟩
  · intro goal
    obtain ⟨b,agrees,model⟩ := (exact a).mpr goal
    refine ⟨b,agrees,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    exact (CNF.eval_eq_true_iff ..).mp model r (mem_localize.mp used).1

theorem localize_sublist [Fintype I] (f : CNF Nat) (aux : Finset Nat)
    (blocks : I → Finset Nat) : (localize f aux blocks).Sublist f :=
  List.filter_sublist ..

end CanonicalResidual.WideAuxiliary.JointBoundary

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.localize_exact
