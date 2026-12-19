import ResidualProbeSharedSeedPairCoverPendantCredit

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.PendantCredit

open Function
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (inner need ports score listScore LocalMin LocalCover)

def conditionedPrice (ps : RookNestedCut.Plan) (weights : Edges) (pins : List Nat) : Nat :=
  listScore weights pins.dedup + RookNestedCut.replay ps weights pins.dedup

theorem local_price {g weights : Edges} {xs pins : List Nat} {ps : RookNestedCut.Plan}
    (built : RookNestedCut.compile (inner g xs) = some ps) (pinsInside : pins ⊆ xs) :
    LocalMin g weights xs pins.toFinset (conditionedPrice ps weights pins) := by
  let cost := conditionedPrice ps weights pins
  let paid := listScore weights pins.dedup
  have demandIn : pins.dedup.toFinset = pins.toFinset := by ext x; simp
  have test (budget : Nat) : cost ≤ budget ↔
      ∃ s, edgeCover (inner g xs) s ∧ score weights s ≤ budget ∧ pins.toFinset ⊆ s := by
    have split := RookCliqueCut.paid_split (q := ((inner g xs,weights),budget))
      (xs := pins.dedup) (List.nodup_dedup _)
    change _ ↔ paid ≤ budget ∧ weightedWithin ((Pivot.drop (inner g xs) pins.dedup,weights),budget-paid) at split
    rw [demandIn,← RookNestedCut.replay_exact built weights pins.dedup (budget-paid)] at split
    rw [split]
    change paid + RookNestedCut.replay ps weights pins.dedup ≤ budget ↔ _
    omega
  have lower (s : Finset Nat) (hit : LocalCover g xs pins.toFinset s) : cost ≤ score weights s :=
    (test _).mpr ⟨s,hit.2.2,Nat.le_refl _,hit.2.1⟩
  obtain ⟨s,covers,le,hasPins⟩ := (test cost).mp (Nat.le_refl _)
  let t := s ∩ xs.toFinset
  have fit : LocalCover g xs pins.toFinset t := by
    refine ⟨Finset.inter_subset_right,fun x hx => Finset.mem_inter.mpr
      ⟨hasPins hx,List.mem_toFinset.mpr (pinsInside (List.mem_toFinset.mp hx))⟩,?_⟩
    intro e he
    have inside := (CoverPlateau.mem_inner.mp he).2
    exact (covers e he).imp
      (fun first => Finset.mem_inter.mpr ⟨first,List.mem_toFinset.mpr inside.1⟩)
      (fun second => Finset.mem_inter.mpr ⟨second,List.mem_toFinset.mpr inside.2⟩)
  have mono : score weights t ≤ score weights s := Finset.sum_le_sum_of_subset Finset.inter_subset_left
  exact ⟨⟨t,fit,Nat.le_antisymm (mono.trans le) (lower t fit)⟩,lower⟩

abbrev Offer := (Nat × List Nat) × (Nat × Nat)

def Sound (q : WeightedQuery) (o : Offer) : Prop :=
  ports q.1.1 o.1.2 = [o.1.1] ∧
    LocalMin q.1.1 q.1.2 o.1.2 ∅ o.2.1 ∧
    LocalMin q.1.1 q.1.2 o.1.2 (need q.1.1 o.1.2 o.1.1).toFinset o.2.2

def pricePlan (q : WeightedQuery) (u : Nat) (xs : List Nat) (ps : RookNestedCut.Plan) : Offer :=
  ((u,xs),(conditionedPrice ps q.1.2 [],conditionedPrice ps q.1.2 (need q.1.1 xs u)))

def summarize (q : WeightedQuery) (u : Nat) (xs : List Nat) : Option Offer :=
  if ports q.1.1 xs == [u] then (RookNestedCut.compile (inner q.1.1 xs)).map (pricePlan q u xs) else none

theorem summarize_exact {q : WeightedQuery} {u : Nat} {xs : List Nat} {o : Offer}
    (h : summarize q u xs = some o) : o.1 = (u,xs) ∧ Sound q o := by
  by_cases single : ports q.1.1 xs = [u]
  · cases ready : RookNestedCut.compile (inner q.1.1 xs) with
    | none => simp [summarize,single,ready] at h
    | some ps =>
      have eq : pricePlan q u xs ps = o := by simpa [summarize,single,ready] using h
      subst o
      have allowed : need q.1.1 xs u ⊆ xs := fun _ hx => (CoverPlateau.mem_need.mp hx).1
      refine ⟨rfl,single,?_,local_price ready allowed⟩
      have base := local_price (weights := q.1.2) ready (pins := []) (List.nil_subset xs)
      change LocalMin q.1.1 q.1.2 xs ∅ (conditionedPrice ps q.1.2 [])
      simpa only [List.toFinset_nil] using base
  · simp [summarize,single] at h

theorem summarize_none {q : WeightedQuery} {u : Nat} {xs : List Nat} :
    summarize q u xs = none ↔ ports q.1.1 xs ≠ [u] ∨
      RookNestedCut.compile (inner q.1.1 xs) = none := by
  cases h : RookNestedCut.compile (inner q.1.1 xs) <;>
    by_cases single : ports q.1.1 xs = [u] <;> simp [summarize,h,single]

def regions (g : Edges) (u : Nat) : List (List Nat) :=
  CoverAdditive.parts g ((vertices g).filter fun x => x != u)

def atRoot (q : WeightedQuery) (u : Nat) : Option Offer :=
  (regions q.1.1 u).findSome? (summarize q u)

def discover (q : WeightedQuery) : Option Offer :=
  (vertices q.1.1).findSome? (atRoot q)

theorem discover_exact {q : WeightedQuery} {o : Offer} (h : discover q = some o) : Sound q o := by
  obtain ⟨_,_,before⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_,_,found⟩ := List.exists_of_findSome?_eq_some before
  exact (summarize_exact found).2

theorem discover_none (q : WeightedQuery) : discover q = none ↔
    ∀ u ∈ vertices q.1.1, ∀ xs ∈ regions q.1.1 u,
      ports q.1.1 xs ≠ [u] ∨ RookNestedCut.compile (inner q.1.1 xs) = none := by
  simp only [discover,atRoot,List.findSome?_eq_none_iff,summarize_none]

def commit (q : WeightedQuery) (o : Offer) : Option WeightedQuery :=
  if payment q.1.2 o.1.1 o.2.1 o.2.2 ≤ q.2
  then some (contract q o.1.2 o.1.1 o.2.1 o.2.2)
  else none

def step (state : Option WeightedQuery) : Option WeightedQuery :=
  state.bind fun q => (discover q).elim (some q) (commit q)

open LeafCredit (fuel)

theorem step_exact (state : Option WeightedQuery) : LeafCredit.Holds (step state) ↔ LeafCredit.Holds state := by
  cases state with
  | none => rfl
  | some q =>
    cases found : discover q with
    | none => simp [step,found]
    | some o =>
      obtain ⟨port,low,high⟩ := discover_exact found
      have equiv := contract_exact (q := q) port low high
      by_cases enough : payment q.1.2 o.1.1 o.2.1 o.2.2 ≤ q.2
      · simpa [step,LeafCredit.Holds,found,commit,enough] using equiv.symm
      · have impossible : ¬ weightedWithin q := fun h => enough (equiv.mp h).1
        simp [step,LeafCredit.Holds,found,commit,enough,impossible]

theorem region_shorter {g : Edges} {xs : List Nat} {u : Nat} (boundary : ports g xs = [u]) :
    (Pivot.drop g xs).length < g.length := by
  have port : u ∈ ports g xs := by simp [boundary]
  obtain ⟨_,x,inRegion,edge⟩ := CoverPlateau.mem_ports.mp port
  have notSame : Pivot.drop g xs ≠ g := by
    intro eq
    rcases edge with forward | backward
    · have h : (u,x) ∈ Pivot.drop g xs := eq.symm ▸ forward
      exact (Pivot.drop_iff.mp h).2.2 inRegion
    · have h : (x,u) ∈ Pivot.drop g xs := eq.symm ▸ backward
      exact (Pivot.drop_iff.mp h).2.1 inRegion
  have sub : (Pivot.drop g xs).Sublist g := List.filter_sublist
  exact lt_of_le_of_ne sub.length_le (fun eq => notSame (sub.eq_of_length eq))

theorem step_progress {s : Option WeightedQuery} (changed : step s ≠ s) : fuel (step s) < fuel s := by
  cases s with
  | none => exact (changed rfl).elim
  | some q =>
    cases found : discover q with
    | none => exact (changed (by simp [step,found])).elim
    | some o =>
      have short := region_shorter (discover_exact found).1
      by_cases enough : payment q.1.2 o.1.1 o.2.1 o.2.2 ≤ q.2
      · simpa [fuel,step,found,commit,enough,contract] using short
      · simp [fuel,step,found,commit,enough]
        omega

private theorem stable {x : Option WeightedQuery} {n : Nat} (safe : fuel x ≤ n) :
    step (step^[n] x) = step^[n] x := by
  induction n generalizing x with
  | zero =>
    change step x = x
    by_contra neq
    have lower := step_progress neq
    omega
  | succ n ih =>
    by_cases unchanged : step x = x
    · have all (k : Nat) : step^[k] x = x := by
        induction k with
        | zero => rfl
        | succ j hj => simpa only [Function.iterate_succ_apply',hj] using unchanged
      rw [all,unchanged]
    · rw [Function.iterate_succ_apply]
      exact ih (by have := step_progress unchanged; omega)

def reduce (q : WeightedQuery) : Option WeightedQuery := step^[q.1.1.length] (some q)

theorem reduce_fixed (q : WeightedQuery) : step (reduce q) = reduce q :=
  stable (show fuel (some q) ≤ q.1.1.length from Nat.le_refl _)

theorem reduce_exact (q : WeightedQuery) : LeafCredit.Holds (reduce q) ↔ weightedWithin q := by
  have keeps (n : Nat) (start : Option WeightedQuery) : LeafCredit.Holds (step^[n] start) ↔ LeafCredit.Holds start := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact (step^[n] start)).trans ih
  exact keeps _ _

def solve (q : WeightedQuery) : Option Bool := (reduce q).elim (some false) LeafCredit.solve

theorem solve_exact {q : WeightedQuery} {b : Bool} (answer : solve q = some b) :
    b = true ↔ weightedWithin q := by
  have held := reduce_exact q
  cases reduced : reduce q with
  | none =>
    have no : ¬ weightedWithin q := by simpa only [LeafCredit.Holds,reduced,Option.elim_none] using held.mpr
    have eq : false = b := by simpa only [solve,reduced,Option.elim_none,Option.some.injEq] using answer
    subst b
    simp [no]
  | some r =>
    have prior : LeafCredit.solve r = some b := by simpa only [solve,reduced,Option.elim_some] using answer
    exact (LeafCredit.solve_exact prior).trans (by simpa only [reduced,LeafCredit.Holds,Option.elim_some] using held)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.PendantCredit
