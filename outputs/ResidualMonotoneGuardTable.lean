import ResidualMonotoneCornerBound
import Mathlib.Data.Finset.Powerset

/-! Factor a local refuting clause into its auxiliary guard and the support
of all exterior singleton choices across the guard's active subcube. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

open Cslib.Logic.PL

abbrev Guard (aux : Finset Nat) := Finset (↥aux × Bool)
abbrev Choices (I : Type) (aux : Finset Nat) := I → Phase aux → Finset Nat

def active {aux : Finset Nat} (g : Guard aux) (q : Phase aux) : Prop :=
  ∀ l ∈ g, q l.1 ≠ l.2

def admissible {aux : Finset Nat} (g : Guard aux) : Prop :=
  g.Nonempty ∧ Set.InjOn Prod.fst (↑g : Set (↥aux × Bool))

noncomputable def support {I : Type} {aux : Finset Nat} (C : Choices I aux) (i : I) (g : Guard aux) :
    Finset Nat := by
  classical
  exact (Finset.univ.filter (active g)).biUnion (C i)

theorem mem_support {I : Type} {aux : Finset Nat} {C : Choices I aux} {i : I} {g : Guard aux} {v : Nat} :
    v ∈ support C i g ↔ ∃ q, active g q ∧ v ∈ C i q := by
  classical
  simp [support]

structure Valid {I : Type} (aux : Finset Nat) (blocks : I → Finset Nat) (C : Choices I aux) : Prop where
  inBlock : ∀ i q, C i q ⊆ blocks i
  cover : ∀ p : Picks blocks, ∃ q : Phase aux, ∀ i, (p i).val ∈ C i q
  cuts : ∀ i q, ∃ g : Guard aux, admissible g ∧ active g q ∧ g.card + (support C i g).card ≤ 3

def forget {aux : Finset Nat} (l : ↥aux × Bool) : Literal Nat := (l.1.val,l.2)

theorem forget_injective (aux : Finset Nat) : Function.Injective (forget (aux := aux)) := by
  intro a b same
  exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun l : Literal Nat => l.2) same)

def rowGuard (aux : Finset Nat) (r : Clause Nat) : Guard aux :=
  (r.filterMap fun l => if h : l.1 ∈ aux then some (⟨l.1,h⟩,l.2) else none).toFinset

theorem mem_rowGuard {aux : Finset Nat} {r : Clause Nat} {l : ↥aux × Bool} :
    l ∈ rowGuard aux r ↔ forget l ∈ r := by
  rw [rowGuard,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨x,used,h⟩
    split at h
    · obtain rfl := Option.some.inj h
      exact used
    · contradiction
  · intro used
    refine ⟨forget l,used,?_⟩
    simp [forget,l.1.property]

theorem support_scoped {I : Type} {aux : Finset Nat} {blocks : I → Finset Nat}
    {C : Choices I aux} (inBlock : ∀ i q, C i q ⊆ blocks i) (i : I) (g : Guard aux) :
    support C i g ⊆ blocks i := by
  intro v used
  obtain ⟨q,_,seen⟩ := mem_support.mp used
  exact inBlock i q seen

private theorem guard_clause_support {f : CNF Nat} {aux block : Finset Nat} {r : Clause Nat}
    (positive : ExteriorPositive f aux) (used : r ∈ localPart f aux block)
    {q : Phase aux} (off : active (rowGuard aux r) q)
    {v : Nat} (offered : v ∈ sideChoices f aux block q) : (v,true) ∈ r := by
  have model := (Finset.mem_filter.mp offered).2
  obtain ⟨l,here,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
  have outside : l.1 ∉ aux := by
    intro hidden
    have inGuard : (⟨l.1,hidden⟩,l.2) ∈ rowGuard aux r := mem_rowGuard.mpr here
    exact off _ inGuard (by simpa [withPhase,hidden] using on)
  have sign := positive r (List.mem_filter.mp used).1 l here outside
  have same : l.1 = v := by simpa [withPhase,outside,sign] using on
  exact (Prod.ext same sign : l = (v,true)) ▸ here

theorem table_of_encoding {I : Type} [Fintype I] {f : CNF Nat} {aux : Finset Nat}
    {blocks : I → Finset Nat} (positive : ExteriorPositive f aux)
    (exact : RepresentsAll f aux blocks (fun _ => true))
    (large : ∀ i, 4 ≤ (blocks i).card) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) :
    Valid aux blocks (fun i q => sideChoices f aux (blocks i) q) := by
  classical
  let C : Choices I aux := fun i q => sideChoices f aux (blocks i) q
  have choicesInBlock : ∀ i q, C i q ⊆ blocks i := fun _ _ _ used => (Finset.mem_filter.mp used).1
  have nonempty (i : I) : (blocks i).Nonempty := Finset.card_pos.mp (by have h := large i; omega)
  have external := boundary_disjoint_aux exact nonempty apart
  refine ⟨choicesInBlock,monotone_phase_product_cover positive exact nonempty apart,?_⟩
  intro i q
  obtain ⟨r,used,off,_⟩ := local_refuting_row positive exact q i
  have inF := (List.mem_filter.mp used).1
  let g := rowGuard aux r
  have activeNow : active g q := by
    intro l seen
    exact off (forget l) (mem_rowGuard.mp seen) l.1.property
  have hasAux := positive_row_mentions_aux positive exact large inF (width r inF)
  obtain ⟨l,inRow,inAux⟩ := hasAux
  have guardNonempty : g.Nonempty := ⟨(⟨l.1,inAux⟩,l.2),mem_rowGuard.mpr inRow⟩
  have unique : Set.InjOn Prod.fst (↑g : Set (↥aux × Bool)) := by
    intro a ha b hb same
    have first := activeNow a ha
    have second : q a.1 ≠ b.2 := same.symm ▸ activeNow b hb
    have secondEq : a.2 = b.2 := (by
      decide : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z) _ _ _ first second
    exact Prod.ext same secondEq
  let inner := g.image forget
  let outer := (support C i g).image (fun v => (v,true))
  have inRawInner : inner ⊆ r.toFinset := by
    intro t included
    obtain ⟨a,ag,rfl⟩ := Finset.mem_image.mp included
    exact List.mem_toFinset.mpr (mem_rowGuard.mp ag)
  have inRawOuter : outer ⊆ r.toFinset := by
    intro t included
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp included
    obtain ⟨phase,openGuard,offered⟩ := mem_support.mp hv
    exact List.mem_toFinset.mpr (guard_clause_support positive used openGuard offered)
  have separate : Disjoint inner outer := by
    apply Finset.disjoint_left.mpr
    intro t hInside hOutside
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hInside
    obtain ⟨v,seen,same⟩ := Finset.mem_image.mp hOutside
    have sameVar : v = a.1.val := congrArg (fun l : Literal Nat => l.1) same
    have inside : v ∈ aux := sameVar.symm ▸ a.1.property
    exact Finset.disjoint_left.mp (external i) (support_scoped choicesInBlock i g seen) inside
  have total : (inner ∪ outer).card ≤ r.length :=
    (Finset.card_le_card (Finset.union_subset inRawInner inRawOuter)).trans (List.toFinset_card_le r)
  rw [Finset.card_union_of_disjoint separate] at total
  have iCard : inner.card = g.card := Finset.card_image_of_injective _ (forget_injective aux)
  have oCard : outer.card = (support C i g).card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  rw [iCard,oCard] at total
  exact ⟨g,⟨guardNonempty,unique⟩,activeNow,total.trans (width r inF)⟩

end CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable.table_of_encoding
