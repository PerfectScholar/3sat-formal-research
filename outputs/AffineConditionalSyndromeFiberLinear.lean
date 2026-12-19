import AffineConditionalSyndromeFiberMass

/-! Full individual coordinate variation inside each fibre of a sum of subspaces. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.BitString
open scoped BigOperators

abbrev LocalSpace (m : Nat) (gs : Blocks) (i : Fin gs.length) := span m gs[i.val]
abbrev Vectors (m : Nat) (gs : Blocks) := (i : Fin gs.length) → LocalSpace m gs i

def sumMap (m : Nat) (gs : Blocks) : Vectors m gs →ₗ[Bool] Word m where
  toFun u := ∑ i, (u i : Word m)
  map_add' u v := by
    change (∑ i, ((u i : Word m) + (v i : Word m))) = _
    rw [Finset.sum_add_distrib]
  map_smul' c u := by
    change (∑ i, c • (u i : Word m)) = c • ∑ i, (u i : Word m)
    rw [Finset.smul_sum]

theorem generators_le {m : Nat} {rows : Options} {H : Submodule Bool (Word m)}
    (good : ∀ row ∈ rows, ofList m row ∈ H) : span m rows ≤ H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact good _ (List.getElem_mem i.isLt)

theorem read_single {m : Nat} {gs : Blocks} (i : Fin gs.length) (v : LocalSpace m gs i) :
    sumMap m gs (Pi.single i v) = (v : Word m) := by
  change (∑ j, ((Pi.single i v : Vectors m gs) j : Word m)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ diff
    simp [Pi.single_eq_of_ne diff]
  · simp

theorem range_sum (m : Nat) (gs : Blocks) : LinearMap.range (sumMap m gs) = span m gs.flatten := by
  apply le_antisymm
  · intro z used
    obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp used
    change (∑ j, (u j : Word m)) ∈ _
    apply (span m gs.flatten).sum_mem
    intro j _
    exact span_mono m (fun _ h => List.mem_flatten.mpr ⟨gs[j.val],List.getElem_mem j.isLt,h⟩)
      (u j).property
  · apply generators_le
    intro v hv
    obtain ⟨b,hb,inside⟩ := List.mem_flatten.mp hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    let j : Fin gs.length := ⟨i,hi⟩
    let row : LocalSpace m gs j := ⟨ofList m v,own_span m inside⟩
    exact LinearMap.mem_range.mpr ⟨Pi.single j row,read_single j row⟩

def without (gs : Blocks) (i : Nat) : Options :=
  ((gs.zipIdx.filter fun p => p.2 != i).map Prod.fst).flatten

def redundant (gs : Blocks) : Bool :=
  gs.zipIdx.all fun p => p.1.all (inSpan (without gs p.2))

private theorem without_range {m : Nat} {gs : Blocks} (i : Fin gs.length) {v : Word m}
    (inRest : v ∈ span m (without gs i.val)) :
    ∃ u : Vectors m gs, u i = 0 ∧ sumMap m gs u = v := by
  let K := LinearMap.ker (LinearMap.proj i : Vectors m gs →ₗ[Bool] LocalSpace m gs i)
  have inclusion : span m (without gs i.val) ≤ K.map (sumMap m gs) := by
    apply generators_le
    intro row inRows
    obtain ⟨b,used,inBlock⟩ := List.mem_flatten.mp inRows
    obtain ⟨⟨rows,j⟩,marked,eq⟩ := List.mem_map.mp used
    change rows = b at eq
    subst rows
    obtain ⟨listed,diff⟩ := List.mem_filter.mp marked
    have other : j ≠ i.val := by simpa using diff
    have get := List.mk_mem_zipIdx_iff_getElem?.mp listed
    obtain ⟨hj,here⟩ := List.getElem?_eq_some_iff.mp get
    let k : Fin gs.length := ⟨j,hj⟩
    have different : i ≠ k := fun h => other ((congrArg Fin.val h).symm)
    have inLocal : row ∈ gs[k.val] := by simpa only [k,here] using inBlock
    let a : LocalSpace m gs k := ⟨ofList m row,own_span m inLocal⟩
    refine Submodule.mem_map.mpr ⟨Pi.single k a,?_,read_single k a⟩
    apply LinearMap.mem_ker.mpr
    change (Pi.single k a : Vectors m gs) i = 0
    simp [Pi.single_eq_of_ne different]
  obtain ⟨u,zero,eq⟩ := Submodule.mem_map.mp (inclusion inRest)
  exact ⟨u,LinearMap.mem_ker.mp zero,eq⟩

theorem vector_double {m : Nat} (a : Word m) : a + a = 0 := by
  funext j
  change a j + a j = (0 : Bool)
  cases a j <;> rfl

theorem kernel_variation {m : Nat} {gs : Blocks}
    (wide : ∀ b ∈ gs, ∀ r ∈ b, r.length = m) (ok : redundant gs = true)
    (i : Fin gs.length) (a : LocalSpace m gs i) :
    ∃ v : Vectors m gs, sumMap m gs v = 0 ∧ v i = a := by
  have inclusion : LocalSpace m gs i ≤ span m (without gs i.val) := by
    apply generators_le
    intro row used
    have mark : (gs[i.val], i.val) ∈ gs.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by simp)
    have pairCheck := List.all_eq_true.mp ok _ mark
    have yes := List.all_eq_true.mp pairCheck _ used
    have h := (inSpan_exact _ _).mp yes
    rw [wide _ (List.getElem_mem i.isLt) row used] at h
    exact h
  obtain ⟨u,zero,eq⟩ := without_range i (inclusion a.property)
  refine ⟨u + Pi.single i a, ?_, ?_⟩
  · rw [map_add,eq,read_single,vector_double]
  · change u i + (Pi.single i a : Vectors m gs) i = a
    simp [zero]

theorem fibre_uniform {m : Nat} {gs : Blocks} (z : Word m)
    (vary : ∀ i (a : LocalSpace m gs i), ∃ δ : Vectors m gs, sumMap m gs δ = 0 ∧ δ i = a)
    [Fintype {v : Vectors m gs // sumMap m gs v = z}]
    (i : Fin gs.length) [DecidableEq (LocalSpace m gs i)] (a : LocalSpace m gs i) :
    ((Finset.univ : Finset {v : Vectors m gs // sumMap m gs v = z}).filter
      (fun x => x.val i = a)).card =
    ((Finset.univ : Finset {v : Vectors m gs // sumMap m gs v = z}).filter
      (fun x => x.val i = 0)).card := by
  classical
  let F := {v : Vectors m gs // sumMap m gs v = z}
  let points (b : LocalSpace m gs i) := (Finset.univ : Finset F).filter fun x => x.val i = b
  obtain ⟨δ,sumZero,atI⟩ := vary i a
  have twice : δ + δ = 0 := by
    funext j
    apply Subtype.ext
    exact vector_double (δ j : Word m)
  have twiceA : a + a = 0 := Subtype.ext (vector_double (a : Word m))
  let shift (x : F) : F := ⟨x.val+δ, by rw [map_add,x.property,sumZero,add_zero]⟩
  have involutive (x : F) : shift (shift x) = x := by
    apply Subtype.ext
    change (x.val+δ)+δ = x.val
    rw [add_assoc,twice,add_zero]
  let equiv : ↥(points a) ≃ ↥(points 0) :=
    { toFun := fun x => ⟨shift x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change x.val.val i + δ i = 0
        rw [(Finset.mem_filter.mp x.property).2,atI,twiceA]⟩⟩
      invFun := fun x => ⟨shift x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change x.val.val i + δ i = a
        rw [(Finset.mem_filter.mp x.property).2,atI,zero_add]⟩⟩
      left_inv := fun x => Subtype.ext (involutive x.val)
      right_inv := fun x => Subtype.ext (involutive x.val) }
  have count := Fintype.card_congr equiv
  simpa only [Fintype.card_coe,points] using count

theorem cover_fibre {m : Nat} {gs : Blocks} (z : Word m) (inRange : z ∈ span m gs.flatten)
    (vary : ∀ i (a : LocalSpace m gs i), ∃ δ : Vectors m gs, sumMap m gs δ = 0 ∧ δ i = a)
    (allowed : ∀ i, Finset (LocalSpace m gs i)) (weight : Fin gs.length → Nat) (total : Nat)
    (scaled : ∀ i, Nat.card (LocalSpace m gs i) * weight i = total)
    (room : ∑ i, (Nat.card (LocalSpace m gs i) - (allowed i).card) * weight i < total) :
    ∃ v : Vectors m gs, sumMap m gs v = z ∧ ∀ i, v i ∈ allowed i := by
  classical
  let F := {v : Vectors m gs // sumMap m gs v = z}
  let _ (i : Fin gs.length) : Fintype (LocalSpace m gs i) := Fintype.ofFinite _
  let _ : Fintype F := Fintype.ofFinite _
  have inImage : z ∈ LinearMap.range (sumMap m gs) := by rwa [range_sum]
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp inImage
  let _ : Nonempty F := ⟨⟨w,hw⟩⟩
  let miss (i : Fin gs.length) : Finset (LocalSpace m gs i) := Finset.univ \ allowed i
  let sizes (i : Fin gs.length) :=
    ((Finset.univ : Finset F).filter (fun x => x.val i = 0)).card
  have fits : ∑ i, (miss i).card * weight i < total := by
    simpa only [miss,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Nat.card_eq_fintype_card] using room
  have exactScale : ∀ i, Fintype.card (LocalSpace m gs i) * weight i = total := by
    simpa only [Nat.card_eq_fintype_card] using scaled
  obtain ⟨v,ok⟩ := avoid_mass (α := F) (fun i x => x.val i) miss sizes weight total
    (fun i a => fibre_uniform z vary i a) exactScale fits
  refine ⟨v.val,v.property,fun i => ?_⟩
  simpa only [miss,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using ok i

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
