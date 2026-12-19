import ResidualCNFPinHallPairClasses
import ResidualCNFPinHallMonotone

/-! Critical names admit an exact union of the least Hall cores of their individual reservations. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset
open ChoiceCapacity.HallCore (gap SingleFree)
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)

noncomputable def coreRows (f : CNF Nat) (p : Finset Nat) : Finset (Index (f,[])) :=
  univ.filter fun i => i.val ∈ indices (f,p.toList)

theorem mem_coreRows (f : CNF Nat) (p : Finset Nat) (i : Index (f,[])) :
    i ∈ coreRows f p ↔ i.val ∈ indices (f,p.toList) := by
  simp [coreRows]

set_option backward.isDefEq.respectTransparency false in
theorem coreRows_max_least (f : CNF Nat) (p : Finset Nat) :
    gap (colors (encode (f,p.toList))) (coreRows f p) = reservedDeficit f p ∧
      (∀ s : Finset (Index (f,[])),
        gap (colors (encode (f,p.toList))) s = reservedDeficit f p → coreRows f p ⊆ s) := by
  obtain ⟨d,s,upper,atMax,least,member⟩ := index_characterization (f,p.toList)
  obtain ⟨bound,t,there⟩ := deficit_max (f,p.toList)
  have value : (d : Int) = reservedDeficit f p := by
    have left := bound s
    have right := upper t
    change gap (colors (encode (f,p.toList))) s ≤ reservedDeficit f p at left
    change gap (colors (encode (f,p.toList))) t = reservedDeficit f p at there
    omega
  have same : coreRows f p = s := by
    ext i
    exact (mem_coreRows f p i).trans (member i)
  rw [same,← value]
  exact ⟨atMax,least⟩

set_option backward.isDefEq.respectTransparency false in
theorem coreRows_mono (f : CNF Nat) {p q : Finset Nat} (incl : p ⊆ q) :
    coreRows f p ⊆ coreRows f q := by
  intro i hi
  have scope : p.toList ⊆ q.toList := fun _ hx => mem_toList.mpr (incl (mem_toList.mp hx))
  exact (mem_coreRows f q i).mpr (index_mono scope i ((mem_coreRows f p i).mp hi))

set_option backward.isDefEq.respectTransparency false in
theorem coreRows_list (f : CNF Nat) (p : List Nat) (i : Index (f,[])) :
    i ∈ coreRows f p.toFinset ↔ i.val ∈ indices (f,p) := by
  have copy : p.toFinset.toList ⊆ p := fun _ h => List.mem_toFinset.mp (mem_toList.mp h)
  have back : p ⊆ p.toFinset.toList := fun _ h => mem_toList.mpr (List.mem_toFinset.mpr h)
  rw [mem_coreRows]
  exact ⟨index_mono copy i,index_mono back i⟩

set_option backward.isDefEq.respectTransparency false in
theorem coreRows_union_of_tight (f : CNF Nat) (p q : Finset Nat)
    (tight : reservedDeficit f p + reservedDeficit f q =
      reservedDeficit f (p ∪ q) + reservedDeficit f (p ∩ q)) :
    coreRows f (p ∪ q) = coreRows f p ∪ coreRows f q := by
  have here := (coreRows_max_least f p).1
  have there := (coreRows_max_least f q).1
  have joint := reserved_rows_supermodular f p q (coreRows f p) (coreRows f q)
  rw [here,there,tight] at joint
  have upperUnion := (deficit_max (f,(p ∪ q).toList)).1 (coreRows f p ∪ coreRows f q)
  have upperInter := (deficit_max (f,(p ∩ q).toList)).1 (coreRows f p ∩ coreRows f q)
  change _ ≤ reservedDeficit f (p ∪ q) at upperUnion
  change _ ≤ reservedDeficit f (p ∩ q) at upperInter
  have attains : gap (colors (encode (f,(p ∪ q).toList))) (coreRows f p ∪ coreRows f q) =
      reservedDeficit f (p ∪ q) := by omega
  exact Subset.antisymm ((coreRows_max_least f (p ∪ q)).2 _ attains)
    (union_subset (coreRows_mono f subset_union_left) (coreRows_mono f subset_union_right))

private theorem union_insert_inter_of_fresh {p q : Finset Nat} {x : Nat}
    (sub : p ⊆ q) (fresh : x ∉ q) :
    q ∪ insert x p = insert x q ∧ q ∩ insert x p = p := by
  have included : q ∪ p = q := union_eq_left.mpr sub
  constructor
  · rw [union_insert,included]
  · ext v
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨hq,rfl | hp⟩
      · exact (fresh hq).elim
      · exact hp
    · intro hp
      exact ⟨sub hp,Or.inr hp⟩

theorem critical_scope_union (f : CNF Nat) (p s : Finset Nat)
    (critical : ∀ x ∈ s, reservedDeficit f (insert x p) = reservedDeficit f p + 1) :
    reservedDeficit f (p ∪ s) = reservedDeficit f p + (s.card : Int) ∧
      coreRows f (p ∪ s) = coreRows f p ∪ s.biUnion (fun x => coreRows f (insert x p)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s fresh ih =>
    have raises := critical x (mem_insert_self x s)
    have offBase : x ∉ p := by
      intro onBase
      rw [insert_eq_of_mem onBase] at raises
      omega
    have offScope : x ∉ p ∪ s := fun h => (mem_union.mp h).elim offBase fresh
    obtain ⟨oldValue,oldCore⟩ := ih (fun v hv => critical v (mem_insert_of_mem hv))
    obtain ⟨merged,shared⟩ := union_insert_inter_of_fresh
      (subset_union_left (s₁ := p) (s₂ := s)) offScope
    have super := reservedDeficit_supermodular f (p ∪ s) (insert x p)
    rw [merged,shared,raises] at super
    have limit := (reservedDeficit_insert f (p ∪ s) x).2
    have extra : reservedDeficit f (insert x (p ∪ s)) = reservedDeficit f (p ∪ s) + 1 := by omega
    have tight : reservedDeficit f (p ∪ s) + reservedDeficit f (insert x p) =
        reservedDeficit f ((p ∪ s) ∪ insert x p) + reservedDeficit f ((p ∪ s) ∩ insert x p) := by
      rw [merged,shared,extra,raises]
      omega
    have newCore := coreRows_union_of_tight f (p ∪ s) (insert x p) tight
    rw [merged,oldCore] at newCore
    rw [union_insert]
    constructor
    · rw [extra,oldValue,card_insert_of_notMem fresh]
      omega
    · rw [newCore,biUnion_insert]
      ext i
      simp only [mem_union]
      tauto

theorem same_class_scope_union (f : CNF Nat) (base : Finset Nat)
    (r : SingleFreeName f base) (s : Finset Nat)
    (partners : ∀ x ∈ s, ∃ y : SingleFreeName f base,
      y.val = x ∧ y.val ≠ r.val ∧ sameClass f base y r) :
    reservedDeficit f (insert r.val base ∪ s) = reservedDeficit f base + (s.card : Int) ∧
      coreRows f (insert r.val base ∪ s) =
        coreRows f (insert r.val base) ∪
          s.biUnion (fun x => coreRows f (insert x (insert r.val base))) := by
  have star (x : Nat) (hx : x ∈ s) :
      reservedDeficit f (insert x (insert r.val base)) =
        reservedDeficit f (insert r.val base) + 1 := by
    obtain ⟨y,rfl,distinct,related⟩ := partners x hx
    have same := pair_loss_classify f base distinct
    have baseline : reservedDeficit f (insert r.val base) = reservedDeficit f base := r.property
    rw [baseline]
    simpa only [ite_eq_left related] using same
  obtain ⟨value,core⟩ := critical_scope_union f (insert r.val base) s star
  have baseline : reservedDeficit f (insert r.val base) = reservedDeficit f base := r.property
  exact ⟨by simpa only [baseline] using value,core⟩

#print axioms coreRows_union_of_tight
#print axioms critical_scope_union
#print axioms same_class_scope_union

end CanonicalResidual.CNFPinHall
