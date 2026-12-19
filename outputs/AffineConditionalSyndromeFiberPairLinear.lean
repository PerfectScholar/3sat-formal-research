import AffineConditionalSyndromeFiberOverlap

/-! Joint variation of two local coordinates and its uniform count in each affine fibre. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.BitString
open scoped BigOperators

def outsidePair (gs : Blocks) (ij : Nat × Nat) : Options :=
  ((gs.zipIdx.filter fun p => p.2 != ij.1 && p.2 != ij.2).map Prod.fst).flatten

def pairRedundant (gs : Blocks) (ij : Nat × Nat) : Bool :=
  (gs.getD ij.1 [] ++ gs.getD ij.2 []).all (inSpan (outsidePair gs ij))

private theorem outside_range {m : Nat} {gs : Blocks} (i j : Fin gs.length) {v : Word m}
    (inRest : v ∈ span m (outsidePair gs (i.val,j.val))) :
    ∃ u : Vectors m gs, u i = 0 ∧ u j = 0 ∧ sumMap m gs u = v := by
  let pi : Vectors m gs →ₗ[Bool] LocalSpace m gs i := LinearMap.proj i
  let pj : Vectors m gs →ₗ[Bool] LocalSpace m gs j := LinearMap.proj j
  let K := LinearMap.ker (pi.prod pj)
  have inclusion : span m (outsidePair gs (i.val,j.val)) ≤ K.map (sumMap m gs) := by
    apply generators_le
    intro row seen
    obtain ⟨b,used,inBlock⟩ := List.mem_flatten.mp seen
    obtain ⟨⟨rows,k⟩,marked,equal⟩ := List.mem_map.mp used
    change rows = b at equal
    subst rows
    obtain ⟨listed,flags⟩ := List.mem_filter.mp marked
    have tests := Bool.and_eq_true_iff.mp flags
    have notI : k ≠ i.val := by simpa using tests.1
    have notJ : k ≠ j.val := by simpa using tests.2
    obtain ⟨hk,here⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp listed)
    let l : Fin gs.length := ⟨k,hk⟩
    have diffI : i ≠ l := fun h => notI ((congrArg Fin.val h).symm)
    have diffJ : j ≠ l := fun h => notJ ((congrArg Fin.val h).symm)
    have present : row ∈ gs[l.val] := by simpa only [l,here] using inBlock
    let a : LocalSpace m gs l := ⟨ofList m row,own_span m present⟩
    refine Submodule.mem_map.mpr ⟨Pi.single l a,?_,read_single l a⟩
    apply LinearMap.mem_ker.mpr
    change ((Pi.single l a : Vectors m gs) i,(Pi.single l a : Vectors m gs) j) = (0,0)
    simp [Pi.single_eq_of_ne diffI,Pi.single_eq_of_ne diffJ]
  obtain ⟨u,zero,eq⟩ := Submodule.mem_map.mp (inclusion inRest)
  have both : (u i,u j) = (0,0) := LinearMap.mem_ker.mp zero
  exact ⟨u,congrArg Prod.fst both,congrArg Prod.snd both,eq⟩

theorem kernel_pair_variation {m : Nat} {gs : Blocks}
    (wide : ∀ b ∈ gs, ∀ v ∈ b, v.length = m)
    {i j : Fin gs.length} (distinct : i ≠ j) (pass : pairRedundant gs (i.val,j.val) = true)
    (a : LocalSpace m gs i) (b : LocalSpace m gs j) :
    ∃ δ : Vectors m gs, sumMap m gs δ = 0 ∧ δ i = a ∧ δ j = b := by
  have includes (k : Fin gs.length) (inside : k = i ∨ k = j) :
      LocalSpace m gs k ≤ span m (outsidePair gs (i.val,j.val)) := by
    apply generators_le
    intro row used
    have inPair : row ∈ gs.getD i.val [] ++ gs.getD j.val [] := by
      rw [List.getD_eq_getElem _ _ i.isLt,List.getD_eq_getElem _ _ j.isLt]
      rcases inside with rfl | rfl
      · exact List.mem_append_left _ used
      · exact List.mem_append_right _ used
    have check := (inSpan_exact _ _).mp (List.all_eq_true.mp pass _ inPair)
    rw [wide _ (List.getElem_mem k.isLt) row used] at check
    exact check
  have can := (span m (outsidePair gs (i.val,j.val))).add_mem
    (includes i (Or.inl rfl) a.property) (includes j (Or.inr rfl) b.property)
  obtain ⟨u,hi,hj,eq⟩ := outside_range i j can
  refine ⟨u + Pi.single i a + Pi.single j b, ?_,?_,?_⟩
  · rw [map_add,map_add,eq,read_single,read_single]
    calc
      _ = ((a : Word m) + a) + ((b : Word m) + b) := by abel
      _ = _ := by rw [vector_double,vector_double,add_zero]
  · change u i + (Pi.single i a : Vectors m gs) i + (Pi.single j b : Vectors m gs) i = a
    simp [hi,Pi.single_eq_of_ne distinct]
  · change u j + (Pi.single i a : Vectors m gs) j + (Pi.single j b : Vectors m gs) j = b
    simp [hj,Pi.single_eq_of_ne distinct.symm]

theorem uniform_read {m : Nat} {gs : Blocks} {Y : Type} [AddCommMonoid Y]
    [Module Bool Y] [DecidableEq Y] (read : Vectors m gs →ₗ[Bool] Y) (z : Word m)
    (vary : ∀ y, ∃ δ : Vectors m gs, sumMap m gs δ = 0 ∧ read δ = y)
    [Fintype {v : Vectors m gs // sumMap m gs v = z}] (y : Y) :
    ((Finset.univ : Finset {v : Vectors m gs // sumMap m gs v = z}).filter
      (fun x => read x.val = y)).card =
    ((Finset.univ : Finset {v : Vectors m gs // sumMap m gs v = z}).filter
      (fun x => read x.val = 0)).card := by
  classical
  let F := {v : Vectors m gs // sumMap m gs v = z}
  let points (a : Y) := (Finset.univ : Finset F).filter fun x => read x.val = a
  obtain ⟨δ,zero,atY⟩ := vary y
  have twice : δ + δ = 0 := funext fun i => Subtype.ext (vector_double (δ i : Word m))
  have twiceY : y + y = 0 := by rw [← atY,← map_add,twice,map_zero]
  let shift (x : F) : F := ⟨x.val+δ,by rw [map_add,x.property,zero,add_zero]⟩
  have involutive (x : F) : shift (shift x) = x := by
    apply Subtype.ext
    change (x.val+δ)+δ = x.val
    rw [add_assoc,twice,add_zero]
  let equiv : ↥(points y) ≃ ↥(points 0) :=
    { toFun := fun x => ⟨shift x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        change read (x.val.val + δ) = 0
        rw [map_add,(Finset.mem_filter.mp x.property).2,atY,twiceY]⟩⟩
      invFun := fun x => ⟨shift x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        change read (x.val.val + δ) = y
        rw [map_add,(Finset.mem_filter.mp x.property).2,atY,zero_add]⟩⟩
      left_inv := fun x => Subtype.ext (involutive x.val)
      right_inv := fun x => Subtype.ext (involutive x.val) }
  simpa only [Fintype.card_coe,points] using Fintype.card_congr equiv

theorem cover_fibre_pair {m : Nat} {gs : Blocks} (z : Word m) (inside : z ∈ span m gs.flatten)
    (wide : ∀ b ∈ gs, ∀ v ∈ b, v.length = m) (all : redundant gs = true)
    (i j : Fin gs.length) (distinct : i ≠ j) (joint : pairRedundant gs (i.val,j.val) = true)
    (allowed : ∀ k, Finset (LocalSpace m gs k)) (weight : Fin gs.length → Nat) (D W : Nat)
    (scale : ∀ k, Nat.card (LocalSpace m gs k) * weight k = D)
    (pairScale : (Nat.card (LocalSpace m gs i) * Nat.card (LocalSpace m gs j)) * W = D)
    (room : ∑ k, (Nat.card (LocalSpace m gs k) - (allowed k).card) * weight k <
      D + (Nat.card (LocalSpace m gs i) - (allowed i).card) *
        (Nat.card (LocalSpace m gs j) - (allowed j).card) * W) :
    ∃ v : Vectors m gs, sumMap m gs v = z ∧ ∀ k, v k ∈ allowed k := by
  classical
  let F := {v : Vectors m gs // sumMap m gs v = z}
  let _ (k : Fin gs.length) : Fintype (LocalSpace m gs k) := Fintype.ofFinite _
  let _ : Fintype F := Fintype.ofFinite _
  have inImage : z ∈ LinearMap.range (sumMap m gs) := by rwa [range_sum]
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp inImage
  let _ : Nonempty F := ⟨⟨w,hw⟩⟩
  let bad (k : Fin gs.length) : Finset (LocalSpace m gs k) := Finset.univ \ allowed k
  let sizes (k : Fin gs.length) := ((Finset.univ : Finset F).filter (fun x => x.val k = 0)).card
  let read : Vectors m gs →ₗ[Bool] LocalSpace m gs i × LocalSpace m gs j :=
    (LinearMap.proj i).prod (LinearMap.proj j)
  let both := ((Finset.univ : Finset F).filter (fun x => read x.val = 0)).card
  have jointUniform (y : LocalSpace m gs i × LocalSpace m gs j) :
      ((Finset.univ : Finset F).filter (fun x => (x.val i,x.val j) = y)).card = both := by
    apply uniform_read read z _ y
    rintro ⟨a,b⟩
    obtain ⟨δ,h,eqI,eqJ⟩ := kernel_pair_variation wide distinct joint a b
    exact ⟨δ,h,Prod.ext eqI eqJ⟩
  have enough : ∑ k, (bad k).card * weight k < D + ((bad i).card * (bad j).card) * W := by
    simpa only [bad,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      Nat.card_eq_fintype_card] using room
  have s : ∀ k, Fintype.card (LocalSpace m gs k) * weight k = D := by
    simpa only [Nat.card_eq_fintype_card] using scale
  have ps : (Fintype.card (LocalSpace m gs i) * Fintype.card (LocalSpace m gs j)) * W = D := by
    simpa only [Nat.card_eq_fintype_card] using pairScale
  obtain ⟨v,admitted⟩ := avoid_with_overlap (A := F) (fun k x => x.val k) bad sizes weight D
    (fun k a => fibre_uniform z (kernel_variation wide all) k a) s i j distinct both W jointUniform ps enough
  exact ⟨v.val,v.property,fun k => by
    simpa only [bad,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using admitted k⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
