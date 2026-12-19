import ResidualUnitBankAdaptiveSharedGateLocalWitness
import ResidualHornPairLinearBarrier

/-! In a linear three-CNF, a third row meeting two target names is the
only extra interaction to exclude. The remaining rows can share a seed. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.LocalWitness

open Cslib.Logic.PL
open DistinctSupports (support support_mem)

set_option maxHeartbeats 1700000

private theorem same_clause_of_two_names {f : CNF Nat} (linear : HornPair.LinearThree f)
    {p q : Clause Nat} (hp : p ∈ f) (hq : q ∈ f) {x y : Nat}
    (xp : x ∈ support p) (yp : y ∈ support p) (xq : x ∈ support q) (yq : y ∈ support q)
    (apart : x ≠ y) : p = q := by
  by_contra diff
  have many := Finset.one_lt_card.mpr
    ⟨x,Finset.mem_inter.mpr ⟨xp,xq⟩,y,Finset.mem_inter.mpr ⟨yp,yq⟩,apart⟩
  exact (not_lt_of_ge (linear.2 p hp q hq diff)) many

private theorem in_support {p : Clause Nat} {l : Lit} (hl : l ∈ p) : l.1 ∈ support p :=
  support_mem.mpr ⟨l,hl,rfl⟩

theorem fork_of_linear {f : CNF Nat} {s : List Nat} {v : Nat} {p n left right : Clause Nat}
    (linear : HornPair.LinearThree f) (small : s.length ≤ 3) (inside : v ∈ s)
    (away : ∀ l ∈ left ++ right, l.1 ∉ s) (distinct : ((left ++ right).map Prod.fst).Nodup)
    (positive : p ∈ f) (posPerm : p.Perm ((v,true) :: left))
    (negative : n ∈ f) (negPerm : n.Perm ((v,false) :: right))
    (noOther : ∀ q ∈ f, q ≠ p → q ≠ n →
      ∀ l ∈ q, ∀ k ∈ q, l ∈ left ++ right → k ∈ left ++ right → l.1 = k.1) :
    Fork f s v left right := by
  classical
  refine ⟨inside,away,distinct,⟨p,positive,posPerm⟩,⟨n,negative,negPerm⟩,?_⟩
  let rest := s.toFinset.erase v
  have restSmall : rest.card ≤ 2 := by
    have cap := (List.toFinset_card_le s).trans small
    have count := Finset.card_erase_add_one (List.mem_toFinset.mpr inside)
    change rest.card + 1 = s.toFinset.card at count
    omega
  have remainder (q : Clause Nat) (hq : q ∈ focus f (addNames (left ++ right).contains s))
      (neP : ¬ q.Perm ((v,true) :: left)) (neN : ¬ q.Perm ((v,false) :: right)) :
      rest ⊆ support q ∧ 2 ≤ rest.card := by
    obtain ⟨listed,allowed⟩ := mem_focus.mp hq
    have otherP : q ≠ p := fun eq => neP (by simpa [eq] using posPerm)
    have otherN : q ≠ n := fun eq => neN (by simpa [eq] using negPerm)
    have nameAllowed (x : Nat) (hx : x ∈ support q) : x ∈ s ∨ ∃ l ∈ q, l ∈ left ++ right ∧ l.1 = x := by
      obtain ⟨l,hl,rfl⟩ := support_mem.mp hx
      rcases Bool.or_eq_true_iff.mp (allowed l hl) with inBlock | atBoundary
      · exact Or.inl (List.contains_iff_mem.mp inBlock)
      · exact Or.inr ⟨l,hl,List.contains_iff_mem.mp atBoundary,rfl⟩
    have noPivotAndPort {l : Lit} (hasPivot : v ∈ support q) (hl : l ∈ q) (port : l ∈ left ++ right) : False := by
      have apart : v ≠ l.1 := fun eq => away l port (eq ▸ inside)
      rcases List.mem_append.mp port with inLeft | inRight
      · exact otherP (same_clause_of_two_names linear listed positive hasPivot (in_support hl)
          (in_support (l := (v,true)) (posPerm.mem_iff.mpr List.mem_cons_self))
          (in_support (posPerm.mem_iff.mpr (List.mem_cons_of_mem _ inLeft))) apart)
      · exact otherN (same_clause_of_two_names linear listed negative hasPivot (in_support hl)
          (in_support (l := (v,false)) (negPerm.mem_iff.mpr List.mem_cons_self))
          (in_support (negPerm.mem_iff.mpr (List.mem_cons_of_mem _ inRight))) apart)
    have atMostOne : ((support q) \ rest).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨inX,outX⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨inY,outY⟩ := Finset.mem_sdiff.mp hy
      by_cases hit : v ∈ support q
      · have eq (w : Nat) (present : w ∈ support q) (outside : w ∉ rest) : w = v := by
          rcases nameAllowed w present with inner | ⟨l,used,port,_⟩
          · by_contra ne
            exact outside (Finset.mem_erase.mpr ⟨ne,List.mem_toFinset.mpr inner⟩)
          · exact (noPivotAndPort hit used port).elim
        exact (eq x inX outX).trans (eq y inY outY).symm
      · have atPort (w : Nat) (present : w ∈ support q) (outside : w ∉ rest) :
            ∃ l ∈ q, l ∈ left ++ right ∧ l.1 = w := by
          rcases nameAllowed w present with inner | found
          · have ne : w ≠ v := fun eq => hit (eq ▸ present)
            exact (outside (Finset.mem_erase.mpr ⟨ne,List.mem_toFinset.mpr inner⟩)).elim
          · exact found
        obtain ⟨l,hl,lPort,rfl⟩ := atPort x inX outX
        obtain ⟨k,hk,kPort,rfl⟩ := atPort y inY outY
        exact noOther q listed otherP otherN l hl k hk lPort kPort
    have split := Finset.card_sdiff_add_card_inter (support q) rest
    rw [(linear.1 q listed).2] at split
    have big : 2 ≤ (support q ∩ rest).card := by omega
    have subset : support q ∩ rest ⊆ rest := Finset.inter_subset_right
    have full := Finset.eq_of_subset_of_card_le subset (restSmall.trans big)
    exact ⟨fun _ used => (Finset.mem_inter.mp (full.symm ▸ used)).1,big.trans (Finset.card_le_card subset)⟩
  by_cases present : ∃ q ∈ focus f (addNames (left ++ right).contains s),
      ¬ q.Perm ((v,true) :: left) ∧ ¬ q.Perm ((v,false) :: right)
  · obtain ⟨q,hq,neP,neN⟩ := present
    obtain ⟨within,count⟩ := remainder q hq neP neN
    have one : 0 < rest.card := by omega
    obtain ⟨u,hu⟩ := Finset.card_pos.mp one
    obtain ⟨lit,seen,_⟩ := support_mem.mp (within hu)
    have used := Finset.mem_erase.mp hu
    have findName : lit.1 = u := by assumption
    refine ⟨fun _ => lit.2,?_⟩
    intro r hr otherP otherN
    have eq : r = q := by
      by_contra ne
      have common : rest ⊆ support r ∩ support q := fun w hw =>
        Finset.mem_inter.mpr ⟨(remainder r hr otherP otherN).1 hw,within hw⟩
      have enough := count.trans (Finset.card_le_card common)
      have atMost := linear.2 r (mem_focus.mp hr).1 q (mem_focus.mp hq).1 ne
      omega
    subst r
    exact ⟨lit,seen,findName ▸ List.mem_toFinset.mp used.2,findName ▸ used.1,rfl⟩
  · exact ⟨fun _ => false,fun q hq np nn => (present ⟨q,hq,np,nn⟩).elim⟩

theorem fork_of_homogeneous_pair {f : CNF Nat} {s : List Nat} {v : Nat} {p n left right : Clause Nat}
    (linear : HornPair.LinearThree f) (small : s.length ≤ 3) (inside : v ∈ s)
    (away : ∀ l ∈ left ++ right, l.1 ∉ s) (distinct : ((left ++ right).map Prod.fst).Nodup)
    (positive : p ∈ f) (posPerm : p.Perm ((v,true) :: left))
    (negative : n ∈ f) (negPerm : n.Perm ((v,false) :: right))
    (leftSigns : ∀ l ∈ left, l.2 = true) (rightSigns : ∀ l ∈ right, l.2 = false)
    (compatible : ∀ q ∈ f, ∀ l ∈ q, ∀ k ∈ q, l ∈ left ++ right → k ∈ left ++ right → l.2 = k.2) :
    Fork f s v left right := by
  apply fork_of_linear linear small inside away distinct positive posPerm negative negPerm
  intro q hq notPos notNeg l hl k hk targetL targetK
  by_contra apart
  have same := compatible q hq l hl k hk targetL targetK
  rcases List.mem_append.mp targetL with inL | inR <;> rcases List.mem_append.mp targetK with kinL | kinR
  · exact notPos (same_clause_of_two_names linear hq positive (in_support hl) (in_support hk)
      (in_support (posPerm.mem_iff.mpr (List.mem_cons_of_mem _ inL)))
      (in_support (posPerm.mem_iff.mpr (List.mem_cons_of_mem _ kinL))) apart)
  · exact Bool.noConfusion ((rightSigns k kinR).symm.trans (same.symm.trans (leftSigns l inL)))
  · exact Bool.noConfusion ((rightSigns l inR).symm.trans (same.trans (leftSigns k kinL)))
  · exact notNeg (same_clause_of_two_names linear hq negative (in_support hl) (in_support hk)
      (in_support (negPerm.mem_iff.mpr (List.mem_cons_of_mem _ inR)))
      (in_support (negPerm.mem_iff.mpr (List.mem_cons_of_mem _ kinR))) apart)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.LocalWitness
