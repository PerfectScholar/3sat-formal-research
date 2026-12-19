import ModThreePairMasksRelativeBucket
import Mathlib.Data.Finset.Card

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative

open Cslib.Logic.PL
open Peel (patch reads owners erase Accepts)
open Sweep (names used)

set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

def project (n : Nat) (rows : System) (j : Nat) : Option (CNF Nat) :=
  let group := owners rows j
  let ports := Bucket.boundary n j group
  if !group.isEmpty && Decidable.decide (ports.length ≤ 3) then
    plan (Contract.core (erase rows j)) group j ports
  else none

def choose (n : Nat) (rows : System) : Option Nat :=
  (List.range n).find? (fun j => (project n rows j).isSome)

def merge (n : Nat) (rows : System) (j : Nat) (f : CNF Nat) : System :=
  erase rows j ++ (f.map (Sweep.row n)).dedup

def step (n : Nat) (rows : System) : System :=
  (choose n rows).elim rows (fun j => (project n rows j).elim rows (merge n rows j))

def run (n : Nat) (rows : System) : System := (step n)^[n] rows

theorem project_spec {n : Nat} {rows : System} {j : Nat} {f : CNF Nat}
    (h : project n rows j = some f) :
    (owners rows j).isEmpty = false ∧ (Bucket.boundary n j (owners rows j)).length ≤ 3 ∧
      plan (Contract.core (erase rows j)) (owners rows j) j
        (Bucket.boundary n j (owners rows j)) = some f := by
  unfold project at h
  dsimp only at h
  split at h
  · rename_i guard
    obtain ⟨live,cap⟩ := Bool.and_eq_true_iff.mp guard
    exact ⟨by simpa using live,of_decide_eq_true cap,h⟩
  · simp at h

theorem choose_project {n : Nat} {rows : System} {j : Nat} (h : choose n rows = some j) :
    ∃ f,project n rows j = some f := by
  have found := List.find?_some (p := fun j => (project n rows j).isSome) h
  cases hit : project n rows j with
  | none => simp [hit] at found
  | some f => exact ⟨f,rfl⟩

private theorem pivot_mem {n : Nat} {rows : System} {j : Nat} (h : choose n rows = some j)
    {f : CNF Nat} (projected : project n rows j = some f) : j ∈ names n rows := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.mem_range.mp (List.mem_of_find?_eq_some h)),?_⟩
  have live := (project_spec projected).1
  cases hit : owners rows j with
  | nil => simp [hit] at live
  | cons r rs =>
    have read : r ∈ owners rows j := by simp [hit]
    exact List.any_eq_true.mpr ⟨r,(List.mem_filter.mp read).1,(List.mem_filter.mp read).2⟩

theorem merge_width {n j : Nat} {rows : System} (size : Width n rows) (f : CNF Nat) :
    Width n (merge n rows j f) := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact size r (List.mem_filter.mp old).1
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp new)
    exact Sweep.row_width n c

theorem merge_exact {n j : Nat} {rows : System} (size : Width n rows) {f : CNF Nat}
    (h : project n rows j = some f) : Accepts n (merge n rows j f) ↔ Accepts n rows := by
  let group := owners rows j
  let rest := erase rows j
  obtain ⟨_,cap,projection⟩ := project_spec h
  have inside : Width n group := fun r hr => size r (List.mem_filter.mp hr).1
  have outside : Width n rest := fun r hr => size r (List.mem_filter.mp hr).1
  have relation (a : Nat → Bool) (keep : ∀ r ∈ rest,value r (seed n a) ≠ 2) :
      (∀ r ∈ (f.map (Sweep.row n)).dedup,value r (seed n a) ≠ 2) ↔
        ∃ b,∀ r ∈ group,value r (seed n (patch a j b)) ≠ 2 := by
    rw [← plan_exact inside cap (Contract.core_width rest) projection (Contract.core_model outside keep),
      CNF.eval_eq_true_iff]
    simp only [List.mem_dedup,List.forall_mem_map]
    refine forall₂_congr fun c hc => Sweep.row_exact ?_ ((plan_output projection).2 c hc).1 a
    intro l hl
    exact List.mem_range.mp (List.mem_filter.mp (((plan_output projection).2 c hc).2 l hl)).1
  constructor
  · rintro ⟨a,ha⟩
    have keep : ∀ r ∈ rest,value r (seed n a) ≠ 2 :=
      fun r hr => ha r (List.mem_append_left _ hr)
    obtain ⟨b,lift⟩ := (relation a keep).mp (fun r hr => ha r (List.mem_append_right _ hr))
    refine ⟨patch a j b,fun r hr => ?_⟩
    cases hit : reads r j with
    | true => exact lift r (List.mem_filter.mpr ⟨hr,hit⟩)
    | false =>
      rw [Peel.unread_value (size r hr) a j b hit]
      exact keep r (List.mem_filter.mpr ⟨hr,by simp [hit]⟩)
  · rintro ⟨a,ha⟩
    have keep : ∀ r ∈ rest,value r (seed n a) ≠ 2 := fun r hr => ha r (List.mem_filter.mp hr).1
    have same : patch a j (a j) = a := by
      funext i
      by_cases hit : i = j <;> simp [patch,hit]
    have after := (relation a keep).mpr ⟨a j,fun r hr => by rw [same]; exact ha r (List.mem_filter.mp hr).1⟩
    exact ⟨a,fun r hr => (List.mem_append.mp hr).elim (keep r) (after r)⟩

private theorem new_unread {n i j : Nat} {rows : System} {f : CNF Nat}
    (projection : project n rows j = some f) (absent : i ∉ Bucket.boundary n j (owners rows j))
    {r : Row} (hr : r ∈ (f.map (Sweep.row n)).dedup) : reads r i = false := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  exact Sweep.row_unread (fun l hl h => absent (h ▸ ((plan_output (project_spec projection).2.2).2 c hc).2 l hl))

private theorem merge_subset {n j : Nat} {rows : System} {f : CNF Nat}
    (projection : project n rows j = some f) : names n (merge n rows j f) ⊆ names n rows := by
  intro i hi
  obtain ⟨range,hit⟩ := Finset.mem_filter.mp hi
  obtain ⟨r,hr,positive⟩ := List.any_eq_true.mp hit
  refine Finset.mem_filter.mpr ⟨range,?_⟩
  rcases List.mem_append.mp hr with old | new
  · exact List.any_eq_true.mpr ⟨r,(List.mem_filter.mp old).1,positive⟩
  · have boundary : i ∈ Bucket.boundary n j (owners rows j) := by
      by_contra missing
      rw [new_unread projection missing new] at positive
      contradiction
    have scan := (List.mem_filter.mp boundary).2
    obtain ⟨p,hp,read⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp scan).2
    exact List.any_eq_true.mpr ⟨p,(List.mem_filter.mp hp).1,read⟩

theorem merge_removes {n j : Nat} {rows : System} {f : CNF Nat}
    (projection : project n rows j = some f) : j ∉ names n (merge n rows j f) := by
  intro h
  obtain ⟨r,hr,read⟩ := List.any_eq_true.mp (Finset.mem_filter.mp h).2
  rcases List.mem_append.mp hr with old | new
  · have off := (List.mem_filter.mp old).2
    simp [read] at off
  · have off : j ∉ Bucket.boundary n j (owners rows j) := by simp [Bucket.boundary]
    rw [new_unread projection off new] at read
    contradiction

theorem step_width {n : Nat} {rows : System} (size : Width n rows) : Width n (step n rows) := by
  cases h : choose n rows with
  | none => simpa [step,h] using size
  | some j =>
    obtain ⟨f,hf⟩ := choose_project h
    simpa [step,h,hf] using merge_width (j := j) size f

theorem step_exact {n : Nat} {rows : System} (size : Width n rows) :
    Accepts n (step n rows) ↔ Accepts n rows := by
  cases h : choose n rows with
  | none => simp [step,h]
  | some j =>
    obtain ⟨f,hf⟩ := choose_project h
    simpa [step,h,hf] using merge_exact size hf

theorem step_decreases {n : Nat} {rows : System} {j : Nat} (h : choose n rows = some j) :
    (names n (step n rows)).card < (names n rows).card := by
  obtain ⟨f,hf⟩ := choose_project h
  rw [step,h,Option.elim_some,hf,Option.elim_some]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨merge_subset hf,
    fun eq => merge_removes hf (by rw [eq]; exact pivot_mem h hf)⟩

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

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative
