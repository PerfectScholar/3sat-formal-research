import ResidualMonotoneSelectorSharedSolve

/-! Find the least variable set closed under the supports of common
equations and clauses and containing every variable of the deltas. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000

abbrev Names := List Nat
abbrev Supports := List Names
abbrev Spread := Supports × Names

def supports (c : Closed) : Supports := c.1.map (fun e : Eqn => e.vars) ++ c.2.map (List.map Prod.fst)

def hits (seen row : Names) : Bool := row.any seen.contains

def grow (p : Spread) (seen : Names) : Names :=
  p.2.filter fun n => seen.contains n || p.1.any (fun row => row.contains n && hits seen row)

def initial (p : Spread) (seed : Names) : Names := p.2.filter seed.contains

def within (p : Spread) (seed : Names) : Names :=
  (grow p)^[p.2.length] (initial p seed)

def spread (c : Closed) (seed : Names) : Spread :=
  let rows := supports c
  (rows,(seed ++ rows.flatten).dedup)

def reachable (c : Closed) (seed : Names) : Names := within (spread c seed) seed

def ClosedUnder (rows : Supports) (area : Names) : Prop :=
  ∀ r ∈ rows,(∃ v ∈ r,v ∈ area) → r ⊆ area

theorem hits_exact (seen row : Names) :
    hits seen row = true ↔ ∃ n ∈ row,n ∈ seen := by
  simp only [hits,List.any_eq_true,List.contains_iff_mem]

theorem grow_mem (p : Spread) (seen : Names) (n : Nat) :
    n ∈ grow p seen ↔ n ∈ p.2 ∧ (n ∈ seen ∨ ∃ r ∈ p.1,n ∈ r ∧ hits seen r = true) := by
  simp only [grow,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true]

theorem step_sublist (p : Spread) (seed : Names) (i : Nat) :
    ((grow p)^[i] (initial p seed)).Sublist p.2 := by
  cases i with
  | zero => exact List.filter_sublist
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

private theorem canon_filter (catalogue : Names) (f : Nat → Bool) :
    (catalogue.filter f) = catalogue.filter (catalogue.filter f).contains := by
  apply List.filter_congr
  intro n used
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_filter,used,true_and]

private theorem state_canon (p : Spread) (s : Names) (i : Nat) :
    let curr := (grow p)^[i] (initial p s)
    curr = p.2.filter curr.contains := by
  cases i with
  | zero => exact canon_filter _ _
  | succ i =>
    simp only [Function.iterate_succ_apply',grow]
    exact canon_filter _ _

private theorem step_includes (p : Spread) (seed : Names) (i : Nat) :
    ((grow p)^[i] (initial p seed)) ⊆ ((grow p)^[i+1] (initial p seed)) := by
  intro n used
  rw [Function.iterate_succ_apply']
  exact (grow_mem ..).mpr ⟨(step_sublist p seed i).subset used,.inl used⟩

theorem within_fixed (p : Spread) (seed : Names) (distinct : p.2.Nodup) :
    grow p (within p seed) = within p seed := by
  classical
  let state (i : Nat) := (grow p)^[i] (initial p seed)
  let limit := p.2.length
  have one (i : Nat) : state (i+1) = grow p (state i) := Function.iterate_succ_apply' _ _ _
  have nd (i : Nat) : (state i).Nodup := (step_sublist p seed i).nodup distinct
  have atMost (i : Nat) : (state i).length ≤ limit := (step_sublist p seed i).length_le
  have equal (i : Nat) (size : (state (i+1)).length ≤ (state i).length) : state (i+1) = state i := by
    have incl : (state i).toFinset ⊆ (state (i+1)).toFinset := fun n used =>
      List.mem_toFinset.mpr (step_includes p seed i (List.mem_toFinset.mp used))
    have cap : (state (i+1)).toFinset.card ≤ (state i).toFinset.card := by
      simpa only [List.toFinset_card_of_nodup (nd _)] using size
    have sameSet := Finset.eq_of_subset_of_card_le incl cap
    calc
      state (i+1) = p.2.filter (state (i+1)).contains := state_canon p seed (i+1)
      _ = p.2.filter (state i).contains := by
        apply List.filter_congr
        intro n _
        apply Bool.eq_iff_iff.mpr
        simpa only [List.contains_iff_mem,List.mem_toFinset] using
          (show n ∈ (state (i+1)).toFinset ↔ n ∈ (state i).toFinset by rw [sameSet])
      _ = state i := (state_canon p seed i).symm
  have later (i j : Nat) (steady : state (i+1) = state i) : state (i+j) = state i := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ,one,ih,← one,steady]
  change grow p (state limit) = state limit
  rw [← one]
  by_contra notFixed
  have strict (i : Nat) (hi : i ≤ limit) : (state i).length < (state (i+1)).length := by
    by_contra slow
    have stop := equal i (Nat.le_of_not_gt slow)
    have same j (h : i ≤ j) : state j = state i := by
      have atJ := later i (j-i) stop
      rwa [Nat.add_sub_of_le h] at atJ
    exact notFixed ((same (limit+1) (by omega)).trans (same limit hi).symm)
  have lower (i : Nat) (hi : i ≤ limit+1) : i ≤ (state i).length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have gain := strict i (by omega)
      have earlier := ih (by omega)
      omega
  have last := lower (limit+1) (Nat.le_refl _)
  have max := atMost (limit+1)
  omega

theorem reachable_contains (c : Closed) (seed : Names) : seed ⊆ reachable c seed := by
  intro n used
  let p := spread c seed
  have start : n ∈ initial p seed :=
    List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_append_left _ used),List.contains_iff_mem.mpr used⟩
  have remains (i : Nat) : n ∈ (grow p)^[i] (initial p seed) := by
    induction i with
    | zero => exact start
    | succ i ih => exact step_includes p seed i ih
  exact remains p.2.length

theorem reachable_closed (c : Closed) (seed : Names) : ClosedUnder (supports c) (reachable c seed) := by
  intro row used joined n inRow
  obtain ⟨v,atRow,reached⟩ := joined
  let p := spread c seed
  have steady : grow p (reachable c seed) = reachable c seed := within_fixed p seed (List.nodup_dedup _)
  have known : n ∈ p.2 := List.mem_dedup.mpr
    (List.mem_append_right _ (List.mem_flatten.mpr ⟨row,used,inRow⟩))
  have touch : hits (reachable c seed) row = true := (hits_exact ..).mpr ⟨v,atRow,reached⟩
  rw [← steady]
  exact (grow_mem ..).mpr ⟨known,.inr ⟨row,used,inRow,touch⟩⟩

theorem reachable_least {c : Closed} {seed area : Names} (covers : seed ⊆ area)
    (closed : ClosedUnder (supports c) area) : reachable c seed ⊆ area := by
  let p := spread c seed
  have each (i : Nat) : ((grow p)^[i] (initial p seed)) ⊆ area := by
    induction i with
    | zero =>
      intro n used
      exact covers (List.contains_iff_mem.mp (List.mem_filter.mp used).2)
    | succ i ih =>
      intro n used
      rw [Function.iterate_succ_apply'] at used
      rcases ((grow_mem ..).mp used).2 with known | ⟨r,whereSeen,inRow,seen⟩
      · exact ih known
      · obtain ⟨v,atRow,present⟩ := (hits_exact ..).mp seen
        exact closed r whereSeen ⟨v,atRow,ih present⟩ inRow
  exact each p.2.length

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary
