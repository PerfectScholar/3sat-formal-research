import ResidualPortedCubeNative

/-! Copies of the ternary cube share two nonadjacent vertices. -/
namespace CanonicalResidual.TwoAnchorCube

open Cslib.Logic.PL Finset DistinctSupports
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding

def anchor (k : Nat) : Prop := k = 0 ∨ k = 4

def place (i k : Nat) : Nat :=
  if k = 0 ∨ k = 4 then k else 32 * (i + 1) + k

def copy (i : Nat) : CNF Nat := PortedCube.table.relabel (place i)
def table (n : Nat) : CNF Nat := (List.range n).flatMap copy
def stride (n : Nat) : Nat := 32 * (n + 1)

theorem place_inj (i : Nat) : Function.Injective (place i) := by
  intro x y eq
  unfold place at eq
  split at eq <;> split at eq <;> omega

private theorem common_anchor {i j x y : Nat} (ne : i ≠ j) (hx : x < 27) (hy : y < 27)
    (same : place i x = place j y) : anchor (place i x) := by
  unfold place at same ⊢
  split at same <;> split at same
  · simp_all [anchor]
  · simp_all [anchor]
  · simp_all [anchor]
  · simp_all [anchor]
    omega

theorem place_mod (i : Nat) {k : Nat} (hk : k < 27) : place i k % 32 = k := by
  unfold place
  split <;> omega

theorem place_small {n i k : Nat} (hi : i < n) (hk : k < 27) : place i k < stride n := by
  unfold place stride
  split <;> omega

theorem local_row {n i : Nat} (hi : i < n) {r : Clause Nat} (h : r ∈ PortedCube.table) :
    r.relabel (place i) ∈ table n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map_of_mem h⟩

theorem var_origin {n x : Nat} (h : x ∈ (table n).vars) :
    ∃ i < n, ∃ k < 27, x = place i k := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp h
  obtain ⟨i,hi,inside⟩ := List.mem_flatMap.mp hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inside
  obtain ⟨⟨k,s⟩,hs,eq⟩ := List.mem_map.mp hl
  have bounds := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,s,hs⟩)
  exact ⟨i,List.mem_range.mp hi,k,bounds,(congrArg (fun l : Literal Nat => l.1) eq).symm⟩

theorem live {n i k : Nat} (hi : i < n) (hk : k < 27) : place i k ∈ (table n).vars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (PortedCube.table_live hk)
  exact CNF.mem_vars.mpr ⟨_,local_row hi hr,b,List.mem_map_of_mem (f := Prod.map (place i) id) hl⟩

private theorem support_range {r : Clause Nat} (hr : r ∈ PortedCube.table) {x : Nat}
    (hx : x ∈ support r) : x < 27 := by
  obtain ⟨⟨k,b⟩,hl,rfl⟩ := support_mem.mp hx
  exact PortedCube.table_range (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)

private theorem no_anchor_pair (r : Clause Nat) (hr : r ∈ PortedCube.table) :
    ¬ (0 ∈ support r ∧ 4 ∈ support r) := by
  have checked : PortedCube.table.all (fun q => decide (¬ (0 ∈ support q ∧ 4 ∈ support q))) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

private theorem anchor_preimage {i k : Nat} (h : anchor k) : place i k = k := ite_eq_left h

private theorem intersection {i j : Nat} (ne : i ≠ j) {r q : Clause Nat}
    (hr : r ∈ PortedCube.table) (hq : q ∈ PortedCube.table) :
    (support (r.relabel (place i)) ∩ support (q.relabel (place j))).card ≤ 1 := by
  rw [support_relabel,support_relabel]
  generalize he : (support r).image (place i) ∩ (support q).image (place j) = shared
  have only (x : Nat) (hx : x ∈ shared) : anchor x := by
    rw [← he] at hx
    obtain ⟨left,right⟩ := Finset.mem_inter.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp left
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp right
    exact common_anchor ne (support_range hr ha) (support_range hq hb) eq.symm
  have oneMissing : ¬ (0 ∈ shared ∧ 4 ∈ shared) := by
    rintro ⟨zero,four⟩
    have pull {k : Nat} (tag : anchor k) (found : k ∈ shared) : k ∈ support r := by
      rw [← he] at found
      obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp found).1
      rw [← anchor_preimage (i := i) tag] at eq
      exact (place_inj i eq) ▸ hp
    exact no_anchor_pair r hr ⟨pull (.inl rfl) zero,pull (.inr rfl) four⟩
  by_cases zero : 0 ∈ shared
  · have sub : shared ⊆ {0} := fun x hx => Finset.mem_singleton.mpr
      ((only x hx).resolve_right (fun eq => oneMissing ⟨zero,eq ▸ hx⟩))
    simpa using Finset.card_le_card sub
  · have sub : shared ⊆ {4} := fun x hx => Finset.mem_singleton.mpr
      ((only x hx).resolve_left (fun eq => zero (eq ▸ hx)))
    simpa using Finset.card_le_card sub

theorem linear (n : Nat) : HornPair.LinearThree (table n) := by
  have cp (i : Nat) : HornPair.LinearThree (copy i) :=
    relabel_linear PortedCube.template.linear (place_inj i)
  constructor
  · intro r hr
    obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
    exact (cp i).1 r used
  · intro r hr q hq ne
    obtain ⟨i,_,left⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,right⟩ := List.mem_flatMap.mp hq
    by_cases eq : i = j
    · subst j
      exact (cp i).2 r left q right ne
    · obtain ⟨r,hrLocal,rfl⟩ := List.mem_map.mp left
      obtain ⟨q,hqLocal,rfl⟩ := List.mem_map.mp right
      exact intersection eq hrLocal hqLocal

private theorem clause_inj (i : Nat) : Function.Injective (Clause.relabel (place i)) := by
  apply List.map_injective_iff.mpr
  rintro ⟨v,b⟩ ⟨w,c⟩ eq
  change (place i v,b) = (place i w,c) at eq
  obtain ⟨names,signs⟩ := Prod.mk.inj eq
  exact Prod.ext (place_inj i names) signs

theorem dense (n : Nat) : CNFPinHall.Dense (table n) := by
  intro x hx
  obtain ⟨i,hi,k,hk,rfl⟩ := var_origin hx
  let incident := PortedCube.table.toFinset.filter fun r => k ∈ support r
  have sub : incident.image (Clause.relabel (place i)) ⊆
      (table n).toFinset.filter (fun r => place i k ∈ support r) := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨row,hit⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (local_row hi (List.mem_toFinset.mp row)),
      by rw [support_relabel]; exact Finset.mem_image.mpr ⟨k,hit,rfl⟩⟩
  have size := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (clause_inj i)] at size
  exact (PortedCube.template.dense k (PortedCube.table_live hk)).trans size

theorem signs (n : Nat) : UniformAutarky.MonochromaticOccurrences (table n) := by
  intro x hx b
  obtain ⟨i,hi,k,hk,rfl⟩ := var_origin hx
  obtain ⟨r,hr,hl,mono⟩ := PortedCube.template.signs k (PortedCube.table_live hk) b
  refine ⟨_,local_row hi hr,List.mem_map_of_mem (f := Prod.map (place i) id) hl,?_⟩
  intro l used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  exact mono q hq

theorem template {n : Nat} (positive : 0 < n) : PortedLinearPadding.Template (stride n) (table n) :=
  ⟨by unfold stride; omega,linear n,by simpa [place] using live positive (k := 0) (by decide),
    fun _ hk => by obtain ⟨i,hi,j,hj,rfl⟩ := var_origin hk; exact place_small hi hj,dense n,signs n⟩

def model (b : Bool) (v : Nat) : Bool := PortedCube.model b (v % 32)

theorem root_phase (b : Bool) : model b 0 = b := PortedCube.root_phase b

theorem phase_model (n : Nat) (b : Bool) : (table n).eval (model b) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
  have localModel : (copy i).eval (model b) = true := by
    rw [copy,CNF.eval_relabel]
    have same : PortedCube.table.eval (model b ∘ place i) =
        PortedCube.table.eval (PortedCube.model b) := by
      apply CNF.eval_congr
      intro k hk
      simp [model,place_mod i (PortedCube.table_range hk)]
    exact same.trans (PortedCube.phase_model b)
  exact (CNF.eval_eq_true_iff ..).mp localModel r used

end CanonicalResidual.TwoAnchorCube
