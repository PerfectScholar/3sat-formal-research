import ResidualProbeSharedSeedPairFixedPointCoverage

/-! The exact two-state cover cost of a bounded region with one attachment. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant

open Cslib.Logic.PL Cslib.Complexity
open Leaves.Closure.Joint
open Neighborhood.Crown (incident incident_iff)

def hits (g : Edges) (xs : List Nat) : Bool :=
  g.all fun e => xs.contains e.1 || xs.contains e.2

theorem hits_exact {g : Edges} {xs : List Nat} : hits g xs = true ↔ edgeCover g xs.toFinset := by
  simp [hits,edgeCover,List.all_eq_true]

def alternatives : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => [[]]
  | k+1, x :: xs =>
    let rest := alternatives k xs
    rest ++ rest.map (x :: ·)

theorem alternatives_complete {k : Nat} {xs : List Nat} (fit : xs.length ≤ k) :
    alternatives k xs = xs.sublists' := by
  induction k generalizing xs with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fit)
    simp [empty,alternatives]
  | succ k ih =>
    cases xs with
    | nil => simp [alternatives]
    | cons x xs =>
      have rest : xs.length ≤ k := Nat.le_of_succ_le_succ fit
      simp [alternatives,ih rest]

def feasibleTable (g : Edges) (fixed : List Nat) (table : List (List Nat)) (k : Nat) : Bool :=
  table.any fun t => decide (t.length ≤ k) && hits g (fixed ++ t)

def feasible (g : Edges) (fixed xs : List Nat) (k : Nat) : Bool :=
  feasibleTable g fixed (alternatives 6 xs) k

def costTable (g : Edges) (fixed : List Nat) (table : List (List Nat)) : Option Nat :=
  (List.range 7).find? (feasibleTable g fixed table)

def cost (g : Edges) (fixed xs : List Nat) : Option Nat :=
  costTable g fixed (alternatives 6 xs)

def profile (g : Edges) (r : Nat) (xs : List Nat) : Option Nat × Option Nat :=
  let part := incident g xs
  let table := alternatives 6 xs
  (costTable part [r] table,costTable part [] table)

theorem profile_eq (g : Edges) (r : Nat) (xs : List Nat) :
    profile g r xs = (cost (incident g xs) [r] xs,cost (incident g xs) [] xs) := rfl

structure LocalMin (g : Edges) (fixed xs : List Nat) (n : Nat) : Prop where
  witness : ∃ s : Finset Nat,s ⊆ xs.toFinset ∧ edgeCover g (fixed.toFinset ∪ s) ∧ s.card = n
  lower : ∀ s : Finset Nat,s ⊆ xs.toFinset → edgeCover g (fixed.toFinset ∪ s) → n ≤ s.card

theorem feasible_exact {g : Edges} {fixed xs : List Nat} {k : Nat} (ok : xs.Nodup) (fit : xs.length ≤ 6) :
    feasible g fixed xs k = true ↔
      ∃ s : Finset Nat,s ⊆ xs.toFinset ∧ edgeCover g (fixed.toFinset ∪ s) ∧ s.card ≤ k := by
  simp only [feasible,feasibleTable,alternatives_complete fit,List.any_eq_true,List.mem_sublists',Bool.and_eq_true,
    decide_eq_true_eq,hits_exact,List.toFinset_append]
  constructor
  · rintro ⟨t,sub,bound,hit⟩
    refine ⟨t.toFinset,fun v hv => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hv)),hit,?_⟩
    rwa [List.toFinset_card_of_nodup (sub.nodup ok)]
  · rintro ⟨s,within,hit,bound⟩
    let chosen := xs.filter fun v => decide (v ∈ s)
    have same : chosen.toFinset = s := by
      ext v
      simp only [chosen,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (within h),h⟩⟩
    have count : chosen.length = s.card :=
      (List.toFinset_card_of_nodup (ok.filter _)).symm.trans (congrArg Finset.card same)
    exact ⟨chosen,List.filter_sublist,count ▸ bound,same.symm ▸ hit⟩

theorem cost_exact {g : Edges} {fixed xs : List Nat} {n : Nat} (ok : xs.Nodup) (fit : xs.length ≤ 6)
    (answer : cost g fixed xs = some n) : LocalMin g fixed xs n := by
  obtain ⟨passes,i,idx,eq,earlier⟩ := List.find?_eq_some_iff_getElem.mp answer
  have index : i = n := by simpa using eq
  have bound (s : Finset Nat) (within : s ⊆ xs.toFinset) (hit : edgeCover g (fixed.toFinset ∪ s)) :
      n ≤ s.card := by
    by_contra h
    have before : s.card < i := by omega
    have accepts := (feasible_exact ok fit).mpr ⟨s,within,hit,le_rfl⟩
    change feasibleTable g fixed (alternatives 6 xs) s.card = true at accepts
    have rejected := earlier s.card before
    simp [accepts] at rejected
  obtain ⟨s,within,hit,count⟩ := (feasible_exact ok fit).mp passes
  exact ⟨⟨s,within,hit,Nat.le_antisymm count (bound s within hit)⟩,bound⟩

theorem cost_exists {g : Edges} {fixed xs : List Nat} (ok : xs.Nodup) (fit : xs.length ≤ 6)
    (all : edgeCover g (fixed.toFinset ∪ xs.toFinset)) :
    ∃ n,cost g fixed xs = some n := by
  cases answer : cost g fixed xs with
  | none =>
    have mem : xs.length ∈ List.range 7 := List.mem_range.mpr (by omega)
    have accepts : feasible g fixed xs xs.length = true :=
      (feasible_exact ok fit).mpr ⟨xs.toFinset,fun _ h => h,all,(List.toFinset_card_of_nodup ok).le⟩
    exact ((List.find?_eq_none.mp answer) _ mem accepts).elim
  | some n => exact ⟨n,rfl⟩

theorem cover_mono {g : Edges} {a b : Finset Nat} (sub : a ⊆ b) (hit : edgeCover g a) :
    edgeCover g b :=
  fun e he => (hit e he).imp (fun h => sub h) (fun h => sub h)

theorem local_cost_order {g : Edges} {r : Nat} {xs : List Nat} {a b : Nat}
    (yes : LocalMin g [r] xs a) (no : LocalMin g [] xs b) : a ≤ b := by
  obtain ⟨s,within,hit,count⟩ := no.witness
  have extra : ([] : List Nat).toFinset ∪ s ⊆ [r].toFinset ∪ s := by simp
  exact count ▸ yes.lower s within (cover_mono extra hit)

theorem incident_all (g : Edges) (xs fixed : List Nat) :
    edgeCover (incident g xs) (fixed.toFinset ∪ xs.toFinset) := by
  intro e he
  exact (incident_iff.mp he).2.imp
    (fun h => Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    (fun h => Finset.mem_union_right _ (List.mem_toFinset.mpr h))

theorem incident_cost_bound {g : Edges} {fixed xs : List Nat} {n : Nat}
    (ok : xs.Nodup) (best : LocalMin (incident g xs) fixed xs n) : n ≤ xs.length :=
  (best.lower xs.toFinset (fun _ h => h) (incident_all g xs fixed)).trans_eq (List.toFinset_card_of_nodup ok)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant
