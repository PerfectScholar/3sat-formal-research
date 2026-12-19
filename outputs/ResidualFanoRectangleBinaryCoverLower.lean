import CslibFrontier.Logics.Propositional.CNF.Majority
import Mathlib.Data.Fintype.BigOperators

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryCoverLower

open Cslib.Logic.PL
open Cslib.BitString
open scoped BigOperators

set_option maxHeartbeats 2200000
set_option maxRecDepth 6800

abbrev Coordinate (n : Nat) := Fin n × Fin 3
abbrev Assignment (n : Nat) := Coordinate n → Bool
abbrev OneHotWord (n : Nat) := Fin n → Fin 3

def Holds {n : Nat} (a : Assignment n) : Prop :=
  ∀ i, a (i,0) ≠ a (i,2) ∨ a (i,1) ≠ a (i,2)

def oneHot {n : Nat} (w : OneHotWord n) : Assignment n :=
  fun x => decide (w x.1 = x.2)

theorem all_two_values_extend :
    ∀ (i j : Fin 3) (b c : Bool), (i = j → b = c) →
      ∃ a : Fin 3 → Bool,a i = b ∧ a j = c ∧ (a 0 ≠ a 2 ∨ a 1 ≠ a 2) := by
  decide +kernel

theorem oneHot_satisfies {n : Nat} (w : OneHotWord n) : Holds (oneHot w) := by
  intro i
  change decide (w i = 0) ≠ decide (w i = 2) ∨ decide (w i = 1) ≠ decide (w i = 2)
  have fact : ∀ j : Fin 3, decide (j = 0) ≠ decide (j = 2) ∨
      decide (j = 1) ≠ decide (j = 2) := by decide +kernel
  exact fact (w i)

noncomputable def words {n : Nat} (R : Set (Assignment n)) : Finset (OneHotWord n) := by
  classical
  exact Finset.univ.filter (fun w => oneHot w ∈ R)

theorem words_mem {n : Nat} {R : Set (Assignment n)} {w : OneHotWord n} :
    w ∈ words R ↔ oneHot w ∈ R := by
  classical
  simp only [words,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem column_limit {n : Nat} {R : Set (Assignment n)}
    (closed : Cslib.Logic.IsPolymorphism (Cslib.majority 3) R)
    (sound : ∀ a ∈ R,Holds a) (i : Fin n) :
    ((words R).image (fun w => w i)).card ≤ 2 := by
  classical
  let observed := (words R).image (fun w => w i)
  change observed.card ≤ 2
  by_contra fail
  have count : (Finset.univ : Finset (Fin 3)).card ≤ observed.card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  have all : observed = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) count
  have choose (c : Fin 3) : ∃ w : OneHotWord n,w ∈ words R ∧ w i = c := by
    have used : c ∈ observed := by rw [all]; exact Finset.mem_univ _
    exact Finset.mem_image.mp used
  obtain ⟨u,hu,atU⟩ := choose 0
  obtain ⟨v,hv,atV⟩ := choose 1
  obtain ⟨w,hw,atW⟩ := choose 2
  have merged := (isPolymorphism_majority_iff R).mp closed
    (oneHot u) (words_mem.mp hu) (oneHot v) (words_mem.mp hv) (oneHot w) (words_mem.mp hw)
  have broken := sound _ merged i
  simp [median,oneHot,atU,atV,atW] at broken

theorem one_branch_limit {n : Nat} {R : Set (Assignment n)}
    (closed : Cslib.Logic.IsPolymorphism (Cslib.majority 3) R) (sound : ∀ a ∈ R,Holds a) :
    (words R).card ≤ 2^n := by
  classical
  let observed (i : Fin n) := (words R).image (fun w => w i)
  have included : words R ⊆ Fintype.piFinset observed :=
    fun w hw => Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ hw)
  calc
    (words R).card ≤ (Fintype.piFinset observed).card := Finset.card_le_card included
    _ = ∏ i, (observed i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin n, 2 := Finset.prod_le_prod (fun i _ => column_limit closed sound i)
    _ = 2^n := by simp

theorem explicit_majority_cover_lower {n m : Nat} (R : Fin m → Set (Assignment n))
    (closed : ∀ k,Cslib.Logic.IsPolymorphism (Cslib.majority 3) (R k))
    (exactCover : ∀ a,Holds a ↔ ∃ k,a ∈ R k) :
    3^n ≤ m * 2^n := by
  classical
  let all : Finset (OneHotWord n) := Finset.univ
  have count : all.card = 3^n := by simp [all]
  have cover : all ⊆ Finset.univ.biUnion (fun k => words (R k)) := by
    intro w _
    obtain ⟨k,used⟩ := (exactCover (oneHot w)).mp (oneHot_satisfies w)
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,words_mem.mpr used⟩
  have bound (k : Fin m) (_ : k ∈ Finset.univ) : (words (R k)).card ≤ 2^n :=
    one_branch_limit (closed k) (fun a ha => (exactCover a).mpr ⟨k,ha⟩)
  calc
    3^n = all.card := count.symm
    _ ≤ (Finset.univ.biUnion (fun k => words (R k))).card := Finset.card_le_card cover
    _ ≤ ∑ k : Fin m, (words (R k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin m, 2^n := Finset.sum_le_sum bound
    _ = m * 2^n := by simp

def Projection {n : Nat} (name : Coordinate n → Nat) (g : CNF Nat) : Set (Assignment n) :=
  {a | ∃ b : Nat → Bool,g.eval b = true ∧ ∀ x,b (name x) = a x}

theorem binary_projection_majority {n : Nat} (name : Coordinate n → Nat) {g : CNF Nat}
    (width : ∀ r ∈ g,r.length ≤ 2) : Cslib.Logic.IsPolymorphism (Cslib.majority 3) (Projection name g) := by
  apply (isPolymorphism_majority_iff _).mpr
  rintro x ⟨u,hU,eU⟩ y ⟨v,hV,eV⟩ z ⟨w,hW,eW⟩
  refine ⟨median u v w,(isPolymorphism_majority_iff _).mp (CNF.isPolymorphism_majority width)
    u hU v hV w hW,?_⟩
  intro p
  simp only [median,eU p,eV p,eW p]

theorem explicit_binary_cover_lower {n : Nat} (name : Coordinate n → Nat) (branches : List (CNF Nat))
    (width : ∀ g ∈ branches,∀ r ∈ g,r.length ≤ 2)
    (exactCover : ∀ a,Holds a ↔ ∃ g ∈ branches,a ∈ Projection name g) :
    3^n ≤ branches.length * 2^n := by
  let R (k : Fin branches.length) : Set (Assignment n) := Projection name branches[k]
  apply explicit_majority_cover_lower R
  · intro k
    exact binary_projection_majority name (width _ (List.getElem_mem k.isLt))
  · intro a
    rw [exactCover]
    constructor
    · rintro ⟨g,used,accepted⟩
      obtain ⟨k,h,val⟩ := List.mem_iff_getElem.mp used
      refine ⟨⟨k,h⟩,?_⟩
      change a ∈ Projection name branches[k]
      rw [val]
      exact accepted
    · rintro ⟨k,hit⟩
      exact ⟨branches[k],List.getElem_mem k.isLt,hit⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryCoverLower
