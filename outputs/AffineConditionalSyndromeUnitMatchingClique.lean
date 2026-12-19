import AffineConditionalSyndromeUnitMatching
import AffineConditionalSyndromeSharedTreeClique

namespace BooleanWitnessAlgebra.Conditional.Syndrome.UnitMatching

open Cslib Cslib.BitString
open scoped BigOperators

set_option maxHeartbeats 1800000

private theorem hull_members (rows : Options) : DensePair.hull rows ⊆ rows := by
  have included (todo kept : Options) : todo.foldl DensePair.extend kept ⊆ todo ++ kept := by
    induction todo generalizing kept with
    | nil => exact List.Subset.refl _
    | cons x tail ih =>
      have step : DensePair.extend kept x ⊆ x :: kept := by
        unfold DensePair.extend
        split
        · exact fun _ h => List.mem_cons_of_mem _ h
        · exact List.Subset.refl _
      intro y used
      rcases List.mem_append.mp (ih (DensePair.extend kept x) used) with child | former
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ child)
      · rcases List.mem_cons.mp (step former) with rfl | old
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ old)
  simpa only [DensePair.hull,List.append_nil] using included rows []

private theorem lone_of_single {m : Nat} {w : Bits} (width : w.length = m) (k : Fin m)
    (read : ofList m w = Pi.single k (1 : Bool)) : Lone w := by
  have only (i : Nat) (on : w.getD i false = true) : i = k.val := by
    have hi : i < m := by
      by_contra! large
      have late : w.length ≤ i := width.symm ▸ large
      rw [List.getD_eq_default _ _ late] at on
      contradiction
    let j : Fin m := ⟨i,hi⟩
    have value := congrFun read j
    change w.getD i false = (Pi.single k (1 : Bool) : Word m) j at value
    by_contra apart
    have diff : j ≠ k := fun eq => apart (congrArg Fin.val eq)
    rw [on,Pi.single_eq_of_ne diff,Bool.zero_eq_false] at value
    contradiction
  exact fun i j a b => (only i a).trans (only j b).symm

/-- A private coordinate for each distinct nonzero direction makes the greedy basis
contain every such direction. Their transformed options therefore have one live bit each. -/
theorem shape_of_separated (q : Instance)
    (wide : ∀ x ∈ q.2.flatten, x.length = q.1.length)
    (neutral : ∀ row ∈ q.2, zeroWord q.1 ∈ row)
    (separates : ∀ x ∈ q.2.flatten, ofList q.1.length x = 0 ∨
      ∃ j : Fin q.1.length, ofList q.1.length x j = true ∧
        ∀ y ∈ q.2.flatten, y ≠ x → ofList q.1.length y j = false) :
    Shape (BasisComponents.transform q (BasisComponents.basis q)) := by
  let m := q.1.length
  let bs := BasisComponents.basis q
  have independent : Function.Injective (BasisComponents.decode m bs) :=
    (BasisComponents.hull_decode_bijective wide).injective
  have size (x : Bits) : (BasisComponents.coordinates bs x).length = bs.length :=
    BasisComponents.coordinates_length ..
  have zeroCode {x : Bits} (wx : x.length = m) (zeroX : ofList m x = 0) :
      BasisComponents.coordinates bs x = zeroWord (BasisComponents.coordinates bs q.1) := by
    have mapped : ((BasisComponents.decode m bs 0 : span m bs) : Word m) = ofList m x := by
      rw [map_zero,zeroX]
      rfl
    have coded : ofList bs.length (BasisComponents.coordinates bs x) = 0 :=
      BasisComponents.coordinate_read independent wx mapped
    have base : ofList bs.length (zeroWord (BasisComponents.coordinates bs q.1)) = 0 := by
      have h := read_zero (BasisComponents.coordinates bs q.1)
      rw [size q.1] at h
      exact h
    rw [← ofFn_ofList (size x),coded,← base,ofFn_ofList (by simp [zeroWord,size])]
  constructor
  · intro row used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    change zeroWord (BasisComponents.coordinates bs q.1) ∈ r.map (BasisComponents.coordinates bs)
    rw [← zeroCode (List.length_replicate) (read_zero q.1)]
    exact List.mem_map_of_mem (neutral r hr)
  · intro w member
    obtain ⟨r,hr,hw⟩ := List.mem_flatten.mp member
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    have original := List.mem_flatten.mpr ⟨row,hrow,hx⟩
    rcases separates x original with clears | ⟨j,on,off⟩
    · rw [zeroCode (wide x original) clears]
      intro i j live _
      simp [zeroWord,List.getD_eq_getElem?_getD] at live
    · have inside : x ∈ bs := by
        by_contra no
        let probe : Word m →ₗ[Bool] Bool := LinearMap.proj j
        have dropped : span m bs ≤ LinearMap.ker probe := by
          apply FiberMass.generators_le
          intro y hy
          apply LinearMap.mem_ker.mpr
          change ofList m y j = 0
          rw [Bool.zero_eq_false]
          exact off y (hull_members _ hy) (fun eq => no (eq ▸ hy))
        have contradictionBit := LinearMap.mem_ker.mp
          (dropped (DensePair.hull_covers wide (own_span m original)))
        exact (Ne.symm Bool.false_ne_true) (on.symm.trans (contradictionBit.trans Bool.zero_eq_false))
      obtain ⟨ix,hix,val⟩ := List.mem_iff_getElem.mp inside
      let k : Fin bs.length := ⟨ix,hix⟩
      have own : ((BasisComponents.decode m bs (Pi.single k (1 : Bool)) : span m bs) : Word m) =
          ofList m x := by
        rw [BasisComponents.decode_read,Finset.sum_eq_single k]
        · rw [Pi.single_eq_same,one_smul]
          exact congrArg (ofList m) val
        · intro i _ diff
          rw [Pi.single_eq_of_ne diff,zero_smul]
        · simp
      exact lone_of_single (size x) k (BasisComponents.coordinate_read independent (wide x original) own)

end BooleanWitnessAlgebra.Conditional.Syndrome.UnitMatching

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique

open Cslib Cslib.BitString

set_option maxHeartbeats 2000000

private theorem normal_row {m w : Nat} {u : Point m} (size : w = m*m) (x : Bits) :
    x ∈ DensePair.normalize w (row u) ↔ x ∈ row u := by
  subst w
  have fixes (v : Bits) (used : v ∈ row u) :
      listXor (m*m) [v,DensePair.anchor (row u)] = v := by
    have width : v.length = m*m := by
      change v ∈ zero m :: List.ofFn (edge u) at used
      rcases List.mem_cons.mp used with rfl | other
      · simp [zero]
      · obtain ⟨a,rfl⟩ := List.mem_ofFn.mp other
        simp [edge]
    change listXor (m*m) [v,zero m] = v
    rw [listXor_pair,zero,ofList_ofFn,add_zero,ofFn_ofList width]
  rw [DensePair.normalize_mem]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rwa [fixes _ hv]
  · intro live
    exact ⟨x,live,fixes _ live⟩

private theorem edge_at_unique {m : Nat} (u v : Point m) {x : Bits}
    (offered : x ∈ (blocks m).flatten)
    (on : ofList (m*m) x (finProdFinEquiv (u,v)) = true) :
    x = edge u v := by
  obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp offered
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hr
  change x ∈ zero m :: List.ofFn (edge a) at hx
  rcases List.mem_cons.mp hx with rfl | other
  · simp [zero,Bool.zero_eq_false] at on
  · obtain ⟨b,rfl⟩ := List.mem_ofFn.mp other
    have same : (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by simpa [edge] using on
    rcases same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact edge_comm .. 

theorem unit_recognized {m : Nat} {target : Bits} (size : target.length = m*m) :
    let q := BasisComponents.normalize (target,blocks m)
    UnitMatching.Shape (BasisComponents.transform q (BasisComponents.basis q)) := by
  dsimp only
  let q := BasisComponents.normalize (target,blocks m)
  have width : q.1.length = m*m := by simpa [q,BasisComponents.normalize] using size
  have anyRow {r : Options} (used : r ∈ q.2) :
      ∃ u : Point m, ∀ x, x ∈ r ↔ x ∈ row u := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨u,normal_row size⟩
  have zeroEq : zeroWord q.1 = zero m := by
    simp only [zeroWord,width,zero]
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [Bool.zero_eq_false]
  have lowered {x : Bits} (present : x ∈ q.2.flatten) : x ∈ (blocks m).flatten := by
    obtain ⟨r,used,offered⟩ := List.mem_flatten.mp present
    obtain ⟨u,desc⟩ := anyRow used
    exact List.mem_flatten.mpr ⟨row u,row_present u,(desc x).mp offered⟩
  apply UnitMatching.shape_of_separated q (BasisComponents.normalize_width _)
  · intro r used
    obtain ⟨u,desc⟩ := anyRow used
    apply (desc _).mpr
    rw [zeroEq]
    exact row_zero u
  · intro x present
    have source := lowered present
    obtain ⟨r,used,offered⟩ := List.mem_flatten.mp source
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp used
    change x ∈ zero m :: List.ofFn (edge u) at offered
    rw [width]
    rcases List.mem_cons.mp offered with rfl | later
    · exact .inl (ofList_ofFn _)
    · obtain ⟨v,rfl⟩ := List.mem_ofFn.mp later
      refine .inr ⟨finProdFinEquiv (u,v),by simp [edge],?_⟩
      intro y hy diff
      apply Bool.eq_false_iff.mpr
      exact fun same => diff (edge_at_unique u v (lowered hy) same)

theorem unit_total {m : Nat} {target : Bits} (wide : target.length = m*m) :
    ∃ b, UnitMatching.attemptInBasis (target,blocks m) = some b :=
  UnitMatching.attemptInBasis_complete _ (unit_recognized wide)

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique
