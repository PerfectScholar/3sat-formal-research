import ResidualAffineSignalExteriorSupportDimension

/-! On the compatibility graph obtained by forbidding the two opposite
choices of each coordinate, every graph-only family of clique supersets must
store each full Boolean choice separately. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Lower

open TwoTerminal (Names)
open Triangle (Edges adjacent_exact)
open Dimension (Clique)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (adjacent)

set_option maxRecDepth 7000
set_option maxHeartbeats 4600000

def rail (i : Nat) (value : Bool) : Nat := 2*i + if value then 1 else 0

private theorem bit_bound (value : Bool) : (if value then (1 : Nat) else 0) ≤ 1 := by cases value <;> decide

theorem rail_coordinate (i : Nat) (value : Bool) : rail i value / 2 = i := by
  have upper := bit_bound value
  unfold rail
  omega

theorem rail_distinct (i : Nat) : rail i false ≠ rail i true := by simp [rail]

def ports (n : Nat) : Names := List.range (2*n)

def links (n : Nat) : Edges := (pairs (ports n)).filter fun e => decide (e.1 / 2 ≠ e.2 / 2)

theorem adjacent_iff {n x y : Nat} : adjacent (links n) x y = true ↔ x ∈ ports n ∧ y ∈ ports n ∧ x/2 ≠ y/2 := by
  have listed {x y : Nat} : (x,y) ∈ links n ↔ x ∈ ports n ∧ y ∈ ports n ∧ x < y ∧ x/2 ≠ y/2 := by
    simp [links,List.mem_filter,mem_pairs,and_assoc]
  rw [adjacent_exact]
  constructor
  · rintro (forward | reverse)
    · obtain ⟨hx,hy,_,ne⟩ := listed.mp forward
      exact ⟨hx,hy,ne⟩
    · obtain ⟨hy,hx,_,ne⟩ := listed.mp reverse
      exact ⟨hx,hy,ne.symm⟩
  · rintro ⟨hx,hy,ne⟩
    have different : x ≠ y := fun same => ne (congrArg (· / 2) same)
    rcases lt_or_gt_of_ne different with before | after
    · exact .inl (listed.mpr ⟨hx,hy,before,ne⟩)
    · exact .inr (listed.mpr ⟨hy,hx,after,ne.symm⟩)

def profile {n : Nat} (a : Fin n → Bool) : Finset Nat := Finset.univ.image fun i => rail i.val (a i)

theorem mem_profile {n : Nat} {a : Fin n → Bool} {x : Nat} : x ∈ profile a ↔ ∃ i : Fin n,rail i.val (a i) = x := by
  simp [profile,Finset.mem_image]

theorem profile_scoped {n : Nat} (a : Fin n → Bool) : profile a ⊆ (ports n).toFinset := by
  intro x used
  obtain ⟨i,rfl⟩ := mem_profile.mp used
  apply List.mem_toFinset.mpr
  have small := i.isLt
  have digit := bit_bound (a i)
  simp only [ports,List.mem_range,rail]
  omega

theorem profile_clique {n : Nat} (a : Fin n → Bool) : Clique (links n) (profile a) := by
  intro x hx y hy distinct
  have px := List.mem_toFinset.mp (profile_scoped a hx)
  have py := List.mem_toFinset.mp (profile_scoped a hy)
  apply adjacent_iff.mpr
  refine ⟨px,py,?_⟩
  obtain ⟨i,rfl⟩ := mem_profile.mp hx
  obtain ⟨j,rfl⟩ := mem_profile.mp hy
  rw [rail_coordinate,rail_coordinate]
  exact fun same => distinct (congrArg (fun t : Fin n => rail t.val (a t)) (Fin.ext same))

theorem profile_maximal {n : Nat} {a : Fin n → Bool} {s : Finset Nat} (scope : s ⊆ (ports n).toFinset)
    (valid : Clique (links n) s) (contains : profile a ⊆ s) : s = profile a := by
  refine Finset.Subset.antisymm ?_ contains
  intro x used
  have inScope : x < 2*n := List.mem_range.mp (List.mem_toFinset.mp (scope used))
  let i : Fin n := ⟨x/2,by omega⟩
  have peer : rail i.val (a i) ∈ profile a := mem_profile.mpr ⟨i,rfl⟩
  have same : x = rail i.val (a i) := by
    by_contra different
    have separated := (adjacent_iff.mp (valid x used _ (contains peer) different)).2.2
    rw [rail_coordinate] at separated
    exact separated rfl
  exact same.symm ▸ peer

theorem profile_injective (n : Nat) : Function.Injective (profile (n := n)) := by
  intro a b equal
  funext i
  have own : rail i.val (a i) ∈ profile a := mem_profile.mpr ⟨i,rfl⟩
  obtain ⟨j,found⟩ := mem_profile.mp (equal ▸ own)
  have coord := congrArg (· / 2) found
  rw [rail_coordinate,rail_coordinate] at coord
  have same : j = i := Fin.ext coord
  subst j
  cases A : a i <;> cases B : b i
  · rfl
  · rw [A,B] at found
    exact ((rail_distinct i.val) found.symm).elim
  · rw [A,B] at found
    exact ((rail_distinct i.val) found).elim
  · rfl

def profiles (n : Nat) : Finset (Finset Nat) := Finset.univ.image (profile (n := n))

theorem profiles_count (n : Nat) : (profiles n).card = 2 ^ n := by
  rw [profiles,Finset.card_image_of_injective _ (profile_injective n),Finset.card_univ,Fintype.card_fun]
  simp

theorem profiles_cover (n : Nat) {s : Finset Nat} (scope : s ⊆ (ports n).toFinset) (valid : Clique (links n) s) :
    ∃ t ∈ profiles n,s ⊆ t := by
  let a (i : Fin n) := decide (rail i.val true ∈ s)
  refine ⟨profile a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_⟩
  intro x used
  have bound : x < 2*n := List.mem_range.mp (List.mem_toFinset.mp (scope used))
  let i : Fin n := ⟨x/2,by omega⟩
  have alternatives : x = rail i.val false ∨ x = rail i.val true := by
    change x = rail (x/2) false ∨ x = rail (x/2) true
    simp only [rail,Bool.false_eq_true,ite_false,Nat.add_zero,ite_true]
    omega
  rcases alternatives with negative | positive
  · have off : rail i.val true ∉ s := by
      intro conflict
      have apart : x ≠ rail i.val true := negative ▸ rail_distinct i.val
      have contradiction := (adjacent_iff.mp (valid x used _ conflict apart)).2.2
      exact contradiction (by rw [rail_coordinate])
    exact mem_profile.mpr ⟨i,by simp [a,off,← negative]⟩
  · have on : rail i.val true ∈ s := positive ▸ used
    have choose : a i = true := by simp [a,on]
    exact mem_profile.mpr ⟨i,by rw [choose,← positive]⟩

def Universal (n : Nat) (family : Finset (Finset Nat)) : Prop :=
  (∀ s ∈ family,s ⊆ (ports n).toFinset ∧ Clique (links n) s) ∧
    ∀ s : Finset Nat,s ⊆ (ports n).toFinset → Clique (links n) s → ∃ t ∈ family,s ⊆ t

theorem universal_requires_profiles {n : Nat} {family : Finset (Finset Nat)} (works : Universal n family) :
    profiles n ⊆ family := by
  intro s member
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp member
  obtain ⟨t,listed,contains⟩ := works.2 (profile a) (profile_scoped a) (profile_clique a)
  obtain ⟨inside,clique⟩ := works.1 t listed
  exact profile_maximal inside clique contains ▸ listed

theorem universal_lower {n : Nat} {family : Finset (Finset Nat)} (works : Universal n family) : 2 ^ n ≤ family.card :=
  (profiles_count n).symm ▸ Finset.card_le_card (universal_requires_profiles works)

theorem universal_tight (n : Nat) : Universal n (profiles n) ∧ (profiles n).card = 2 ^ n := by
  refine ⟨⟨?_,fun _ => profiles_cover n⟩,profiles_count n⟩
  intro s listed
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp listed
  exact ⟨profile_scoped a,profile_clique a⟩

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Lower
