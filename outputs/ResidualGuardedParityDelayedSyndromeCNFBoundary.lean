import ResidualGuardedParityDelayedSyndromeCNFCopyStable
import Mathlib.Data.Fintype.Card

/-! Internally consistent partial syndromes retain exactly the source names across a cut. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cofactor (Assignment)
open AffineRows (Equations)
open Cslib.Logic.PL

def boundary (f : CNF Nat) (cut : Finset Nat) : Finset Nat :=
  ((occurrences f).filter fun p => p.1 ∈ cut).image Prod.snd ∩
  ((occurrences f).filter fun p => p.1 ∉ cut).image Prod.snd

theorem mem_boundary {f : CNF Nat} {cut : Finset Nat} {v : Nat} :
    v ∈ boundary f cut ↔
      (∃ i ∈ cut, (i,v) ∈ occurrences f) ∧ ∃ j ∉ cut, (j,v) ∈ occurrences f := by
  constructor
  · intro h
    obtain ⟨left,right⟩ := Finset.mem_inter.mp h
    obtain ⟨⟨i,_⟩,hi,rfl⟩ := Finset.mem_image.mp left
    obtain ⟨⟨j,_⟩,hj,rfl⟩ := Finset.mem_image.mp right
    exact ⟨⟨i,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hi).1⟩,
      j,(Finset.mem_filter.mp hj).2,(Finset.mem_filter.mp hj).1⟩
  · rintro ⟨⟨i,hi,inside⟩,j,hj,outside⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨(i,v),Finset.mem_filter.mpr ⟨inside,hi⟩,rfl⟩,
      Finset.mem_image.mpr ⟨(j,v),Finset.mem_filter.mpr ⟨outside,hj⟩,rfl⟩⟩

noncomputable def copyScope (f : CNF Nat) (cut : Finset Nat) : List Nat :=
  ((occurrences f).filter fun p => p.1 ∈ cut).toList.map fun p => copy p.1 p.2

theorem copy_mem_scope {f : CNF Nat} {cut : Finset Nat} {i v : Nat} :
    copy i v ∈ copyScope f cut ↔ (i,v) ∈ occurrences f ∧ i ∈ cut := by
  simp only [copyScope,List.mem_map,Finset.mem_toList,Finset.mem_filter]
  constructor
  · rintro ⟨⟨j,w⟩,used,eq⟩
    obtain ⟨rfl,rfl⟩ := SignatureImage.coordinate_inj eq
    exact used
  · intro used
    exact ⟨(i,v),used,rfl⟩

noncomputable def partialSignature (f : CNF Nat) (G : Equations) (cut : Finset Nat) (a : Assignment) : Bits :=
  signature (copyScope f cut) G (lift a)

theorem signature_of_side_consistency {f : CNF Nat} (G : Equations) (cut : Finset Nat)
    (x a : Assignment) (agrees : ∀ i ∈ cut, ∀ v, (i,v) ∈ occurrences f → x (copy i v) = a v) :
    signature (copyScope f cut) G x = partialSignature f G cut a := by
  apply List.map_congr_left
  intro e _
  apply value_of_agreement
  intro v hv
  obtain ⟨⟨i,w⟩,used,rfl⟩ := List.mem_map.mp hv
  obtain ⟨seen,inCut⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp used)
  exact (agrees i inCut w seen).trans (lift_copy a i w).symm

theorem partialSignature_eq_iff {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (cut : Finset Nat) (a b : Assignment) :
    partialSignature f G cut a = partialSignature f G cut b ↔ ∀ v ∈ boundary f cut, a v = b v := by
  classical
  unfold partialSignature
  rw [signature_eq_iff_copy_labels exactCopy]
  simp only [lift_copy,copy_mem_scope]
  have parity (x y : Bool) : x = y ↔ x+y = 0 := by cases x <;> cases y <;> decide
  constructor
  · rintro ⟨source,consistent⟩ v hv
    obtain ⟨⟨i,hi,inside⟩,j,hj,outside⟩ := mem_boundary.mp hv
    obtain ⟨p,hp,l,hl,coords⟩ := (occurrence_exact f (i,v)).mp inside
    obtain ⟨q,hq,r,hr,otherCoords⟩ := (occurrence_exact f (j,v)).mp outside
    have lhs := consistent p hp l hl
    have rhs := consistent q hq r hr
    simp only [(Prod.mk.inj coords).1,(Prod.mk.inj coords).2,inside,hi,and_self,ite_true] at lhs
    simp only [(Prod.mk.inj otherCoords).1,(Prod.mk.inj otherCoords).2,hj,and_false,ite_false] at rhs
    exact (parity _ _).mpr (lhs.trans rhs.symm)
  · intro agrees
    let source : Assignment := fun v => if ∃ j ∉ cut, (j,v) ∈ occurrences f then 0 else a v + b v
    refine ⟨source,fun p hp l hl => ?_⟩
    have used := (occurrence_exact f (p.2,l.1)).mpr ⟨p,hp,l,hl,rfl⟩
    by_cases inside : p.2 ∈ cut
    · rw [ite_eq_left ⟨used,inside⟩]
      by_cases outside : ∃ j ∉ cut, (j,l.1) ∈ occurrences f
      · have same := agrees l.1 (mem_boundary.mpr ⟨⟨p.2,inside,used⟩,outside⟩)
        simpa only [source,ite_eq_left outside] using (parity _ _).mp same
      · exact (ite_eq_right outside).symm
    · have outside : ∃ j ∉ cut, (j,l.1) ∈ occurrences f := ⟨p.2,inside,used⟩
      rw [ite_eq_right (fun h => inside h.2),show source l.1 = 0 from ite_eq_left outside]

noncomputable def boundarySignatureEquiv {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (cut : Finset Nat) :
    ({v // v ∈ boundary f cut} → Bool) ≃ Set.range (partialSignature f G cut) := by
  let extend (bits : {v // v ∈ boundary f cut} → Bool) : Assignment :=
    fun v => if h : v ∈ boundary f cut then bits ⟨v,h⟩ else 0
  refine Equiv.ofBijective (fun bits => ⟨partialSignature f G cut (extend bits),⟨extend bits,rfl⟩⟩) ⟨?_,?_⟩
  · intro x y h
    have agrees := (partialSignature_eq_iff exactCopy cut _ _).mp (congrArg Subtype.val h)
    funext v
    simpa only [extend,dite_eq_left v.property] using agrees v.val v.property
  · rintro ⟨_,a,rfl⟩
    refine ⟨fun v => a v,Subtype.ext ((partialSignature_eq_iff exactCopy cut _ _).mpr ?_)⟩
    intro v hv
    exact dite_eq_left hv

theorem partialSignature_count {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (cut : Finset Nat) :
    Nat.card (Set.range (partialSignature f G cut)) = 2^(boundary f cut).card := by
  rw [← Nat.card_congr (boundarySignatureEquiv exactCopy cut)]
  simp [Nat.card_eq_fintype_card]

theorem feasible_partialSignature_count_le {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (cut : Finset Nat) (feasible : Assignment → Prop) :
    Nat.card {s : Bits // ∃ a, feasible a ∧ partialSignature f G cut a = s} ≤ 2^(boundary f cut).card := by
  have : Finite (Set.range (partialSignature f G cut)) :=
    Finite.of_equiv _ (boundarySignatureEquiv exactCopy cut)
  let includeState (s : {s : Bits // ∃ a, feasible a ∧ partialSignature f G cut a = s}) :
      Set.range (partialSignature f G cut) := ⟨s.val,by
    obtain ⟨a,_,eq⟩ := s.property
    exact ⟨a,eq⟩⟩
  rw [← partialSignature_count exactCopy cut]
  apply Nat.card_le_card_of_injective includeState
  intro x y h
  apply Subtype.ext
  exact congrArg (fun t : Set.range (partialSignature f G cut) => t.val) h

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.partialSignature_eq_iff
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.feasible_partialSignature_count_le
