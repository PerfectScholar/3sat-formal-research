import ModThreePairMasksBucketRows
import Mathlib.Data.Finset.Card

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Sweep

open Cslib.Logic.PL
open Peel (patch reads owners erase Accepts)

set_option maxHeartbeats 2150000
set_option maxRecDepth 17000

def eligible (n : Nat) (rows : System) (j : Nat) : Bool :=
  let group := owners rows j
  !group.isEmpty && Decidable.decide ((boundary n j group).length ≤ 2)

def choose (n : Nat) (rows : System) : Option Nat :=
  (List.range n).find? (eligible n rows)

def image (n : Nat) (rows : System) (j : Nat) : System :=
  let group := owners rows j
  ((table group j (boundary n j group)).map (row n)).dedup

def merge (n : Nat) (rows : System) (j : Nat) : System :=
  erase rows j ++ image n rows j

def step (n : Nat) (rows : System) : System :=
  (choose n rows).elim rows (merge n rows)

def run (n : Nat) (rows : System) : System := (step n)^[n] rows

def used (rows : System) (i : Nat) : Bool := rows.any (fun r => reads r i)

def names (n : Nat) (rows : System) : Finset Nat :=
  (Finset.range n).filter (fun i => used rows i = true)

theorem choose_spec {n : Nat} {rows : System} {j : Nat} (h : choose n rows = some j) :
    j ∈ names n rows ∧ (boundary n j (owners rows j)).length ≤ 2 := by
  have found : eligible n rows j = true := List.find?_some (p := eligible n rows) h
  obtain ⟨nonempty,cap⟩ := Bool.and_eq_true_iff.mp found
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (List.mem_range.mp (List.mem_of_find?_eq_some h)),?_⟩,of_decide_eq_true cap⟩
  change (!(owners rows j).isEmpty) = true at nonempty
  cases hit : owners rows j with
  | nil => simp [hit] at nonempty
  | cons r rs =>
    have live : r ∈ owners rows j := by simp [hit]
    exact List.any_eq_true.mpr ⟨r,(List.mem_filter.mp live).1,(List.mem_filter.mp live).2⟩

private theorem table_position {ns : List Nat} {sys : System} {j : Nat}
    {c : Clause Nat} (hc : c ∈ table sys j ns) {l : Literal Nat} (hl : l ∈ c) :
    l.1 ∈ ns := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  exact (List.of_mem_zip hp).1

private theorem image_unread {n j i : Nat} {rows : System}
    (absent : i ∉ boundary n j (owners rows j)) {r : Row} (hr : r ∈ image n rows j) :
    reads r i = false := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  exact row_unread (fun l hl h => absent (h ▸ table_position hc hl))

theorem image_count (n : Nat) (rows : System) (j : Nat) : (image n rows j).length ≤ 4 := by
  refine (List.dedup_sublist _).length_le.trans ?_
  simp only [image,table,List.length_map]
  exact (List.length_filter_le ..).trans (by decide)

theorem merge_width {n j : Nat} {rows : System} (size : Width n rows) : Width n (merge n rows j) := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact size r (List.mem_filter.mp old).1
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp new)
    exact row_width n c

theorem merge_exact {n j : Nat} {rows : System} (size : Width n rows)
    (cap : (boundary n j (owners rows j)).length ≤ 2) :
    Accepts n (merge n rows j) ↔ Accepts n rows := by
  let group := owners rows j
  let ports := boundary n j group
  have inside : Width n group := fun r h => size r (List.mem_filter.mp h).1
  have relation (a : Nat → Bool) : (∀ r ∈ image n rows j,value r (seed n a) ≠ 2) ↔
      ∃ b,∀ r ∈ group,value r (seed n (patch a j b)) ≠ 2 := by
    rw [← table_exact inside cap a,CNF.eval_eq_true_iff]
    change (∀ r ∈ ((table group j ports).map (row n)).dedup,value r (seed n a) ≠ 2) ↔
      ∀ c ∈ table group j ports,c.eval a = true
    simp only [List.mem_dedup,List.forall_mem_map]
    exact forall₂_congr fun c hc => row_exact
      (fun l hl => List.mem_range.mp (List.mem_filter.mp (table_position hc hl)).1)
      (table_width _ _ _ c hc) a
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,localModel⟩ := (relation a).mp (fun r hr => ha r (List.mem_append_right _ hr))
    refine ⟨patch a j b,fun r hr => ?_⟩
    cases hit : reads r j with
    | true => exact localModel r (List.mem_filter.mpr ⟨hr,hit⟩)
    | false =>
      rw [Peel.unread_value (size r hr) a j b hit]
      exact ha r (List.mem_append_left _ (List.mem_filter.mpr ⟨hr,by simp [hit]⟩))
  · rintro ⟨a,ha⟩
    have same : patch a j (a j) = a := by
      funext i
      by_cases h : i = j <;> simp [patch,h]
    have localModel : ∀ r ∈ image n rows j,value r (seed n a) ≠ 2 :=
      (relation a).mpr ⟨a j,fun r hr => by rw [same]; exact ha r (List.mem_filter.mp hr).1⟩
    exact ⟨a,fun r hr => (List.mem_append.mp hr).elim
      (fun old => ha r (List.mem_filter.mp old).1) (localModel r)⟩

private theorem merge_names_subset (n : Nat) (rows : System) (j : Nat) :
    names n (merge n rows j) ⊆ names n rows := by
  intro i hi
  obtain ⟨range,hit⟩ := Finset.mem_filter.mp hi
  obtain ⟨r,hr,uses⟩ := List.any_eq_true.mp hit
  refine Finset.mem_filter.mpr ⟨range,?_⟩
  rcases List.mem_append.mp hr with old | new
  · exact List.any_eq_true.mpr ⟨r,(List.mem_filter.mp old).1,uses⟩
  · have exterior : i ∈ boundary n j (owners rows j) := by
      by_contra h
      rw [image_unread h new] at uses
      contradiction
    have scan := (List.mem_filter.mp exterior).2
    obtain ⟨p,hp,pReads⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp scan).2
    exact List.any_eq_true.mpr ⟨p,(List.mem_filter.mp hp).1,pReads⟩

theorem merge_removes (n : Nat) (rows : System) (j : Nat) :
    j ∉ names n (merge n rows j) := by
  intro h
  obtain ⟨r,hr,uses⟩ := List.any_eq_true.mp (Finset.mem_filter.mp h).2
  rcases List.mem_append.mp hr with old | new
  · have off := (List.mem_filter.mp old).2
    simp [uses] at off
  · have off : j ∉ boundary n j (owners rows j) := by simp [boundary]
    rw [image_unread off new] at uses
    contradiction

theorem step_width {n : Nat} {rows : System} (size : Width n rows) : Width n (step n rows) := by
  cases h : choose n rows with
  | none => simpa [step,h] using size
  | some j => simpa [step,h] using (merge_width (j := j) size)

theorem step_exact {n : Nat} {rows : System} (size : Width n rows) :
    Accepts n (step n rows) ↔ Accepts n rows := by
  cases h : choose n rows with
  | none => simp [step,h]
  | some j => simpa [step,h] using merge_exact size (choose_spec h).2

theorem step_decreases {n : Nat} {rows : System} {j : Nat} (h : choose n rows = some j) :
    (names n (step n rows)).card < (names n rows).card := by
  rw [step,h,Option.elim_some]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨merge_names_subset n rows j,
    fun eq => merge_removes n rows j (by rw [eq]; exact (choose_spec h).1)⟩

private theorem iterate_width {n : Nat} (fuel : Nat) {rows : System} (size : Width n rows) :
    Width n ((step n)^[fuel] rows) := by
  induction fuel generalizing rows with
  | zero => exact size
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_width size)

private theorem iterate_exact {n : Nat} (fuel : Nat) {rows : System} (size : Width n rows) :
    Accepts n ((step n)^[fuel] rows) ↔ Accepts n rows := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (step_width size)).trans (step_exact size)

private theorem iterate_fixed {n fuel : Nat} {rows : System} (bound : (names n rows).card ≤ fuel) :
    choose n ((step n)^[fuel] rows) = none := by
  induction fuel generalizing rows with
  | zero =>
    rw [Function.iterate_zero_apply]
    cases h : choose n rows with
    | none => rfl
    | some j => exact (Nat.not_lt_zero _ ((step_decreases h).trans_le bound)).elim
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases h : choose n rows with
    | none =>
      have stable : step n rows = rows := by simp [step,h]
      rw [stable,Function.iterate_fixed stable]
      exact h
    | some j => exact ih (Nat.lt_succ_iff.mp ((step_decreases h).trans_le bound))

theorem run_width {n : Nat} {rows : System} (size : Width n rows) : Width n (run n rows) :=
  iterate_width n size

theorem run_exact {n : Nat} {rows : System} (size : Width n rows) :
    Accepts n (run n rows) ↔ Accepts n rows := iterate_exact n size

theorem run_fixed (n : Nat) (rows : System) : choose n (run n rows) = none :=
  iterate_fixed (by simpa [names] using Finset.card_filter_le (s := Finset.range n) (fun i => used rows i = true))

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Sweep
