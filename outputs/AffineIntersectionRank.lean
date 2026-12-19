import AffineVolumeSAT
import AffineBoundaryTree
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Bounded local codimension forces a large intersection family when the observation rank is large. -/
namespace AffineIntersectionRank

open AffinePivotDefect AffineScopeJoin Module
open scoped BigOperators

variable {I V : Type} [DecidableEq I] [AddCommGroup V] [Module F₂ V]

abbrev Witness (V : Type) [AddCommGroup V] [Module F₂ V] := V →ₗ[F₂] F₂
abbrev Scopes (I V : Type) [AddCommGroup V] [Module F₂ V] := I → Submodule F₂ V

def scope (S : Scopes I V) (xs : Finset I) : Submodule F₂ V := xs.sup S

def hits (S : Scopes I V) (target : (i : I) → Section (S i)) (i : I) (x : Witness V) : Prop :=
  x.comp (S i).subtype = target i

omit [DecidableEq I] in
theorem scope_mono (S : Scopes I V) {xs ys : Finset I} (le : xs ⊆ ys) :
    scope S xs ≤ scope S ys :=
  Finset.sup_le fun _ h => Finset.le_sup (le h)

theorem irredundant_spanning_family (S : Scopes I V) (all : Finset I) :
    ∃ chosen ⊆ all, scope S chosen = scope S all ∧
      ∀ i ∈ chosen, ¬ S i ≤ scope S (chosen.erase i) := by
  classical
  let spanning := all.powerset.filter fun xs => scope S xs = scope S all
  have candidates : spanning.Nonempty :=
    ⟨all,Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _,rfl⟩⟩
  obtain ⟨chosen,hc,minimal⟩ := Finset.exists_min_image spanning Finset.card candidates
  obtain ⟨sub,full⟩ := Finset.mem_filter.mp hc
  refine ⟨chosen,Finset.mem_powerset.mp sub,full,?_⟩
  intro i hi redundant
  have back : scope S (chosen.erase i) = scope S chosen := by
    nth_rw 2 [← Finset.insert_erase hi]
    exact (Finset.sup_insert.trans (sup_eq_right.mpr redundant)).symm
  have smaller : chosen.erase i ∈ spanning := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp sub)),back.trans full⟩
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hi)) (minimal _ smaller)

section Intersections

variable [Fintype (Witness V)]

noncomputable def cell (S : Scopes I V) (target : (i : I) → Section (S i)) (xs : Finset I) :
    Finset (Witness V) := by
  classical exact Finset.univ.filter fun x => ∀ i ∈ xs, hits S target i x

omit [DecidableEq I] in
theorem mem_cell (S : Scopes I V) (target : (i : I) → Section (S i)) (xs : Finset I) (x : Witness V) :
    x ∈ cell S target xs ↔ ∀ i ∈ xs, hits S target i x := by
  classical simp [cell]

noncomputable def matching (S : Scopes I V) (target : (i : I) → Section (S i)) (xs : Finset I)
    (x : Witness V) : Finset I := by
  classical exact xs.filter fun i => hits S target i x

noncomputable def intersections (S : Scopes I V) (target : (i : I) → Section (S i)) (all : Finset I) :
    Finset (Finset (Witness V)) := by
  classical exact (all.powerset.image (cell S target)).filter Finset.Nonempty

private theorem directed_distinct (S : Scopes I V) (target : (i : I) → Section (S i))
    {base : Finset I} (essential : ∀ i ∈ base, ¬ S i ≤ scope S (base.erase i))
    {x : Witness V} {xs ys : Finset I} (left : xs ⊆ matching S target base x)
    (right : ys ⊆ matching S target base x) {i : I} (hi : i ∈ xs) (absent : i ∉ ys) :
    cell S target xs ≠ cell S target ys := by
  classical
  have hiBase := (Finset.mem_filter.mp (left hi)).1
  have essentialHere := essential i hiBase
  rw [IsConcreteLE.not_le_iff_exists] at essentialHere
  obtain ⟨v,vi,free⟩ := essentialHere
  obtain ⟨d,nonzero,vanishes⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (R := F₂) free inferInstance
  have rightHit : x + d ∈ cell S target ys := by
    apply (mem_cell S target ys _).mpr
    intro j hj
    obtain ⟨inBase,atX⟩ := Finset.mem_filter.mp (right hj)
    have jErase : j ∈ base.erase i := Finset.mem_erase.mpr ⟨fun eq => absent (eq ▸ hj),inBase⟩
    ext w
    have valZero : d w.val = 0 := by
      have inImage : d w.val ∈ (scope S (base.erase i)).map d :=
        Submodule.mem_map.mpr ⟨w.val,(Finset.le_sup (f := S) jErase) w.property,rfl⟩
      simpa [vanishes] using inImage
    change x w.val + d w.val = target j w
    rw [valZero,add_zero]
    exact LinearMap.congr_fun atX w
  intro equal
  have alsoLeft := (mem_cell S target xs _).mp (equal.symm ▸ rightHit) i hi
  have atX := (Finset.mem_filter.mp (left hi)).2
  let z : S i := ⟨v,vi⟩
  have same := (LinearMap.congr_fun alsoLeft z).trans (LinearMap.congr_fun atX z).symm
  change x v + d v = x v at same
  exact nonzero (add_left_cancel (same.trans (add_zero _).symm))

theorem matched_intersections_lower (S : Scopes I V) (target : (i : I) → Section (S i))
    {base all : Finset I} (sub : base ⊆ all)
    (essential : ∀ i ∈ base, ¬ S i ≤ scope S (base.erase i)) (x : Witness V) :
    2 ^ (matching S target base x).card ≤ (intersections S target all).card := by
  classical
  let subsets := (matching S target base x).powerset
  have different : Set.InjOn (cell S target) subsets := by
    intro xs hx ys hy same
    have left := Finset.mem_powerset.mp hx
    have right := Finset.mem_powerset.mp hy
    ext i
    constructor
    · intro hi
      by_contra absent
      exact directed_distinct S target essential left right hi absent same
    · intro hi
      by_contra absent
      exact directed_distinct S target essential right left hi absent same.symm
  rw [← Finset.card_powerset,← Finset.card_image_of_injOn different]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨xs,hs,rfl⟩ := Finset.mem_image.mp ht
  have contained := Finset.mem_powerset.mp hs
  have included : xs ⊆ all := fun _ hi => sub (Finset.mem_filter.mp (contained hi)).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨xs,Finset.mem_powerset.mpr included,rfl⟩,
    ⟨x,(mem_cell S target xs x).mpr fun _ hi => (Finset.mem_filter.mp (contained hi)).2⟩⟩

end Intersections

section Counting

variable [FiniteDimensional F₂ V] [Fintype (Witness V)]

omit [Fintype (Witness V)] in
theorem scope_rank_le (S : Scopes I V) (xs : Finset I) (k : Nat)
    (width : ∀ i ∈ xs, finrank F₂ (S i) ≤ k) :
    finrank F₂ (scope S xs) ≤ k * xs.card := by
  classical
  induction xs using Finset.induction_on with
  | empty =>
    change finrank F₂ ((∅ : Finset I).sup S : Submodule F₂ V) ≤ k * (∅ : Finset I).card
    rw [Finset.sup_empty,finrank_bot]
    exact Nat.zero_le _
  | @insert i xs absent ih =>
    rw [scope,Finset.sup_insert,Finset.card_insert_of_notMem absent,Nat.mul_succ]
    have step := Submodule.finrank_sup_add_finrank_inf_eq (S i) (scope S xs)
    have lo := ih (fun j hj => width j (Finset.mem_insert_of_mem hj))
    have hi := width i (Finset.mem_insert_self _ _)
    change finrank F₂ (S i ⊔ scope S xs : Submodule F₂ V) ≤ _
    omega

omit [FiniteDimensional F₂ V] [Fintype (Witness V)] in
theorem restriction_onto (U : Submodule F₂ V) :
    Function.Surjective (U.subtype.dualMap : Witness V →ₗ[F₂] Section U) := by
  intro value
  obtain ⟨Q,complement⟩ := U.exists_isCompl
  refine ⟨value.comp (U.projectionOnto Q complement),?_⟩
  ext w
  exact congrArg value (U.projectionOnto_apply_left complement w)

omit [DecidableEq I] in
private theorem fiber_card (S : Scopes I V) (target : (i : I) → Section (S i)) (i : I) :
    (cell S target {i}).card * 2 ^ finrank F₂ (S i) = Fintype.card (Witness V) := by
  classical
  let observe := (S i).subtype.dualMap
  have onto : Function.Surjective observe := restriction_onto (S i)
  have count := AffineVolumeSAT.count_preimage observe onto {target i}
  have same : {x : Witness V // observe x ∈ ({target i} : Finset (Section (S i)))} ≃
      ↥(cell S target {i}) := Equiv.subtypeEquivRight (by
    intro x
    rw [mem_cell]
    simp [hits,observe,LinearMap.dualMap_apply'])
  rw [Nat.card_congr same,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_singleton,one_mul] at count
  rw [count,← pow_add]
  have nullity := observe.finrank_range_add_finrank_ker
  have top : observe.range = ⊤ := LinearMap.range_eq_top.mpr onto
  rw [top,finrank_top,Subspace.dual_finrank_eq,Subspace.dual_finrank_eq] at nullity
  rw [add_comm, nullity]
  have total := AffineBoundaryTree.signature_count (⊤ : Submodule F₂ V)
  rw [finrank_top] at total
  rw [← Nat.card_eq_fintype_card]
  exact total.symm.trans (Nat.card_congr ((Submodule.topEquiv (R := F₂) (M := V)).dualMap.toEquiv)).symm

omit [DecidableEq I] in
theorem some_matches_many (S : Scopes I V) (target : (i : I) → Section (S i)) (xs : Finset I)
    (k : Nat) (width : ∀ i ∈ xs, finrank F₂ (S i) ≤ k) :
    ∃ x, xs.card ≤ 2 ^ k * (matching S target xs x).card := by
  classical
  let w : Finset (Witness V) := Finset.univ
  let c := fun x => (matching S target xs x).card
  obtain ⟨x,_,maximal⟩ := Finset.exists_max_image w c ⟨0,Finset.mem_univ _⟩
  have count : (∑ x ∈ w, c x) = ∑ i ∈ xs, (cell S target {i}).card := by
    have rows (x : Witness V) : c x = ∑ i ∈ xs, if hits S target i x then 1 else 0 := by
      simp only [c,matching]
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    have cols (i : I) : (cell S target {i}).card = ∑ x ∈ w, if hits S target i x then 1 else 0 := by
      simp only [w,cell]
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]
      simp
    simp_rw [rows,cols]
    exact Finset.sum_comm
  have below (i : I) (hi : i ∈ xs) : w.card ≤ 2 ^ k * (cell S target {i}).card := by
    rw [Finset.card_univ,← fiber_card S target i,Nat.mul_comm (2^k)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (width i hi))
  have total : xs.card * w.card ≤ w.card * (2 ^ k * c x) := calc
    _ = ∑ _i ∈ xs, w.card := by simp
    _ ≤ ∑ i ∈ xs, 2^k * (cell S target {i}).card := Finset.sum_le_sum below
    _ = 2^k * ∑ y ∈ w, c y := by rw [count,Finset.mul_sum]
    _ ≤ 2^k * ∑ _y ∈ w, c x := Nat.mul_le_mul_left _ (Finset.sum_le_sum maximal)
    _ = _ := by simp [Nat.mul_left_comm]
  refine ⟨x,?_⟩
  have positive : 0 < w.card := Finset.card_pos.mpr ⟨0,Finset.mem_univ _⟩
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_comm w.card (2^k * c x)] using total) positive

/-- There is a compatible subfamily with h independent contributions.
The global rank is at most k times 2^k times h. -/
theorem rank_witness (S : Scopes I V) (target : (i : I) → Section (S i)) (all : Finset I) (k : Nat)
    (width : ∀ i ∈ all, finrank F₂ (S i) ≤ k) :
    ∃ h : Nat, finrank F₂ (scope S all) ≤ (k * 2 ^ k) * h ∧
      2 ^ h ≤ (intersections S target all).card := by
  obtain ⟨base,sub,same,essential⟩ := irredundant_spanning_family S all
  have small (i) (hi : i ∈ base) := width i (sub hi)
  obtain ⟨x,large⟩ := some_matches_many S target base k small
  refine ⟨(matching S target base x).card, ?_, matched_intersections_lower S target sub essential x⟩
  rw [← same,mul_assoc]
  exact (scope_rank_le S base k small).trans (Nat.mul_le_mul_left _ large)

theorem profiles_le_intersection_power (S : Scopes I V) (target : (i : I) → Section (S i))
    (all : Finset I) (k : Nat) (width : ∀ i ∈ all, finrank F₂ (S i) ≤ k) :
    Nat.card (Section (scope S all)) ≤ (intersections S target all).card ^ (k * 2 ^ k) := by
  rw [AffineBoundaryTree.signature_count]
  obtain ⟨h,rank,keys⟩ := rank_witness S target all k width
  calc
    _ ≤ 2 ^ ((k * 2 ^ k) * h) := Nat.pow_le_pow_right (by decide) rank
    _ = (2 ^ h) ^ (k * 2 ^ k) := by rw [← Nat.pow_mul,mul_comm h]
    _ ≤ _ := Nat.pow_le_pow_left keys _

theorem profiles_three (S : Scopes I V) (target : (i : I) → Section (S i))
    (all : Finset I) (width : ∀ i ∈ all, finrank F₂ (S i) ≤ 3) :
    Nat.card (Section (scope S all)) ≤ (intersections S target all).card ^ 24 :=
  profiles_le_intersection_power S target all 3 width

end Counting

omit [DecidableEq I] in
theorem local_profiles_exact (S : Scopes I V) (target : (i : I) → Section (S i)) (all : Finset I) :
    (∃ y : Section (scope S all), ∀ (i : I) (hi : i ∈ all), restrict (Finset.le_sup hi) y ≠ target i) ↔
      ∃ x : Witness V, ∀ i ∈ all, ¬ hits S target i x := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,reads⟩ := restriction_onto (scope S all) y
    refine ⟨x,fun i hi hit => hy i hi ?_⟩
    rw [← reads]
    exact hit
  · rintro ⟨x,hx⟩
    exact ⟨x.comp (scope S all).subtype,fun i hi => hx i hi⟩

end AffineIntersectionRank

#print axioms AffineIntersectionRank.matched_intersections_lower
#print axioms AffineIntersectionRank.rank_witness
#print axioms AffineIntersectionRank.profiles_three
