import ResidualProbeSharedSeedPairCoverRookRecover
import ResidualProbeSharedSeedPairCoverPlateauProbe

/-! At most one vertex of a clique can be omitted. Recover the remaining layout once. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookCliqueCut

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (score listScore listScore_eq)
open RookLayout (Cell FitsLayout labels places conflict conflict_iff)
open CliqueRungs (edgeIn)

def clique (g : Edges) (cut : List Nat) : Bool :=
  cut.all fun x => cut.all fun y => (x == y) || edgeIn g (x,y)

theorem clique_exact {g : Edges} {cut : List Nat} : clique g cut = true ↔
    ∀ x ∈ cut, ∀ y ∈ cut, x ≠ y → (x,y) ∈ g ∨ (y,x) ∈ g := by
  simp only [clique,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,edgeIn,List.contains_iff_mem]
  constructor
  · exact fun h x hx y hy different => (h x hx y hy).resolve_left different
  · intro h x hx y hy
    by_cases same : x = y
    · exact .inl same
    · exact .inr (h x hx y hy same)

def choices (cut : List Nat) : List (Option Nat) := none :: cut.map some

theorem choices_count (cut : List Nat) : (choices cut).length = cut.length + 1 := by simp [choices]

def outside (g : Edges) (cut : List Nat) (omitted : Option Nat) : List Nat :=
  omitted.elim [] fun x => (Pivot.neighbors g x).filter (fun y => !cut.contains y)

def paid (cut forced : List Nat) (omitted : Option Nat) : List Nat :=
  ((cut.filter (fun v => some v != omitted)) ++ forced).dedup

theorem mem_paid {u : Nat} {cut forced : List Nat} {omitted : Option Nat} :
    u ∈ paid cut forced omitted ↔ (u ∈ cut ∧ some u ≠ omitted) ∨ u ∈ forced := by simp [paid]

def loopFree (g : Edges) (omitted : Option Nat) : Bool := omitted.elim true fun x => !edgeIn g (x,x)

private theorem absent_loop {g : Edges} {x : Nat} (ok : loopFree g (some x) = true) : (x,x) ∉ g := by
  simpa [loopFree,edgeIn] using ok

theorem paid_for_cover {g : Edges} {cut : List Nat} {s : Finset Nat}
    (good : clique g cut = true) (hit : edgeCover g s) :
    ∃ omitted ∈ choices cut, loopFree g omitted = true ∧ (paid cut (outside g cut omitted) omitted).toFinset ⊆ s := by
  by_cases full : ∀ x ∈ cut, x ∈ s
  · refine ⟨none,by simp [choices],rfl,?_⟩
    simpa [paid,outside] using (show cut.toFinset ⊆ s from fun _ h => full _ (List.mem_toFinset.mp h))
  · push Not at full
    obtain ⟨x,hx,missing⟩ := full
    have covered {y : Nat} (e : (x,y) ∈ g ∨ (y,x) ∈ g) : y ∈ s :=
      e.elim (fun h => (hit _ h).resolve_left missing) (fun h => (hit _ h).resolve_right missing)
    refine ⟨some x,by simp [choices,hx],?_,?_⟩
    · simpa [loopFree,edgeIn] using (show (x,x) ∉ g from fun e => missing (covered (.inl e)))
    · intro y hy
      rcases mem_paid.mp (List.mem_toFinset.mp hy) with ⟨inside,different⟩ | forced
      · exact covered (clique_exact.mp good x hx y inside (fun eq => different (congrArg some eq.symm)))
      · have adj : y ∈ Pivot.neighbors g x := (List.mem_filter.mp forced).1
        exact covered (Pivot.neighbors_iff.mp adj)

private theorem neither_cut {g : Edges} {cut : List Nat} {omitted : Option Nat}
    (ok : loopFree g omitted = true) {x y : Nat} (edge : (x,y) ∈ g ∨ (y,x) ∈ g)
    (first : x ∉ paid cut (outside g cut omitted) omitted) (second : y ∉ paid cut (outside g cut omitted) omitted) :
    x ∉ cut := by
  intro inside
  have same : some x = omitted := Classical.byContradiction fun h => first (mem_paid.mpr (.inl ⟨inside,h⟩))
  subst omitted
  have apart : y ≠ x := by
    rintro rfl
    exact absent_loop ok (edge.elim id id)
  by_cases there : y ∈ cut
  · exact second (mem_paid.mpr (.inl ⟨there,fun e => apart (Option.some.inj e)⟩))
  · have inOutside : y ∈ outside g cut (some x) := by
      simp [outside,Pivot.neighbors_iff,edge,there]
    exact second (mem_paid.mpr (.inr inOutside))

theorem branch_edges {g : Edges} {cut : List Nat} {omitted : Option Nat}
    (ok : loopFree g omitted = true) :
    Pivot.drop (Pivot.drop g cut) (outside g cut omitted) = Pivot.drop g (paid cut (outside g cut omitted) omitted) := by
  unfold Pivot.drop
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  apply Bool.eq_iff_iff.mpr
  simp [Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨a,b⟩,⟨x,y⟩⟩
    exact ⟨fun h => (mem_paid.mp h).elim (fun h => x h.1) a,
      fun h => (mem_paid.mp h).elim (fun h => y h.1) b⟩
  · rintro ⟨a,b⟩
    obtain ⟨x,y⟩ := e
    exact ⟨⟨fun h => a (mem_paid.mpr (.inr h)),fun h => b (mem_paid.mpr (.inr h))⟩,
      ⟨neither_cut ok (.inl he) a b,neither_cut ok (.inr he) b a⟩⟩

theorem paid_split {q : WeightedQuery} {xs : List Nat} (unique : xs.Nodup) :
    (∃ s : Finset Nat, edgeCover q.1.1 s ∧ score q.1.2 s ≤ q.2 ∧ xs.toFinset ⊆ s) ↔
    listScore q.1.2 xs ≤ q.2 ∧ weightedWithin ((Pivot.drop q.1.1 xs,q.1.2),q.2 - listScore q.1.2 xs) := by
  rw [listScore_eq _ unique]
  constructor
  · rintro ⟨s,hit,budget,subset⟩
    have sum : score q.1.2 (s \ xs.toFinset) + score q.1.2 xs.toFinset = score q.1.2 s :=
      Finset.sum_sdiff subset
    refine ⟨by omega,s \ xs.toFinset,?_,?_⟩
    · intro e he
      obtain ⟨raw,a,b⟩ := Pivot.drop_iff.mp he
      exact (hit e raw).imp (fun h => Finset.mem_sdiff.mpr ⟨h,fun k => a (List.mem_toFinset.mp k)⟩)
        (fun h => Finset.mem_sdiff.mpr ⟨h,fun k => b (List.mem_toFinset.mp k)⟩)
    · change score q.1.2 (s \ xs.toFinset) ≤ q.2 - score q.1.2 xs.toFinset
      omega
  · rintro ⟨afford,t,hit,budget⟩
    refine ⟨xs.toFinset ∪ t,?_,?_,Finset.subset_union_left⟩
    · intro e he
      by_cases a : e.1 ∈ xs
      · exact .inl (Finset.mem_union_left _ (List.mem_toFinset.mpr a))
      by_cases b : e.2 ∈ xs
      · exact .inr (Finset.mem_union_left _ (List.mem_toFinset.mpr b))
      exact (hit e (Pivot.drop_iff.mpr ⟨he,a,b⟩)).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
    · have sum : score q.1.2 ((xs.toFinset ∪ t) \ xs.toFinset) + score q.1.2 xs.toFinset =
          score q.1.2 (xs.toFinset ∪ t) := Finset.sum_sdiff Finset.subset_union_left
      have sub : (xs.toFinset ∪ t) \ xs.toFinset ⊆ t := by
        intro x hx
        obtain ⟨whereIn,notPaid⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp whereIn).resolve_left notPaid
      have lower : score q.1.2 ((xs.toFinset ∪ t) \ xs.toFinset) ≤ score q.1.2 t :=
        Finset.sum_le_sum_of_subset sub
      change score q.1.2 t ≤ q.2 - score q.1.2 xs.toFinset at budget
      omega

def clip (cs : RookLayout.Layout) (gone : List Nat) : RookLayout.Layout :=
  cs.filter fun a => !gone.contains a.1

private theorem mem_clip {cs : RookLayout.Layout} {gone : List Nat} {a : Cell} :
    a ∈ clip cs gone ↔ a ∈ cs ∧ a.1 ∉ gone := by simp [clip]

theorem clip_fits {g : Edges} {cs : RookLayout.Layout} (fitting : FitsLayout g cs) (gone : List Nat) :
    FitsLayout (Pivot.drop g gone) (clip cs gone) := by
  obtain ⟨names,slots,plus,minus⟩ := fitting
  have sub : (clip cs gone).Sublist cs := List.filter_sublist
  refine ⟨(sub.map Prod.fst).nodup names,(sub.map Prod.snd).nodup slots,?_,?_⟩
  · intro e he
    obtain ⟨raw,first,second⟩ := Pivot.drop_iff.mp he
    obtain ⟨a,ha,b,hb,ea,eb,hit⟩ := plus e raw
    exact ⟨a,mem_clip.mpr ⟨ha,ea ▸ first⟩,b,mem_clip.mpr ⟨hb,eb ▸ second⟩,ea,eb,hit⟩
  · intro a ha b hb hit
    obtain ⟨oldA,liveA⟩ := mem_clip.mp ha
    obtain ⟨oldB,liveB⟩ := mem_clip.mp hb
    exact (minus a oldA b oldB hit).imp (fun h => Pivot.drop_iff.mpr ⟨h,liveA,liveB⟩)
      (fun h => Pivot.drop_iff.mpr ⟨h,liveB,liveA⟩)

def decideBranch (q : WeightedQuery) (cut : List Nat) (cs : RookLayout.Layout) (omitted : Option Nat) : Bool :=
  let forced := outside q.1.1 cut omitted
  let fixed := listScore q.1.2 (paid cut forced omitted)
  let residual : WeightedQuery := ((Pivot.drop (Pivot.drop q.1.1 cut) forced,q.1.2),q.2 - fixed)
  loopFree q.1.1 omitted && (decide (fixed ≤ q.2) && (RookLayout.solve residual (clip cs forced)).getD false)

theorem branch_exact {q : WeightedQuery} {cut : List Nat} {cs : RookLayout.Layout}
    (cert : FitsLayout (Pivot.drop q.1.1 cut) cs) (omitted : Option Nat) :
    decideBranch q cut cs omitted = true ↔ loopFree q.1.1 omitted = true ∧
      ∃ s : Finset Nat, edgeCover q.1.1 s ∧ score q.1.2 s ≤ q.2 ∧
        (paid cut (outside q.1.1 cut omitted) omitted).toFinset ⊆ s := by
  let forced := outside q.1.1 cut omitted
  let fixed := listScore q.1.2 (paid cut forced omitted)
  let residual : WeightedQuery := ((Pivot.drop (Pivot.drop q.1.1 cut) forced,q.1.2),q.2 - fixed)
  let cells := clip cs forced
  have ready : FitsLayout residual.1.1 cells := clip_fits cert forced
  have available := RookLayout.solve_available (q := residual) ready
  cases h : RookLayout.solve residual cells with
  | none => simp [h] at available
  | some b =>
    change (loopFree q.1.1 omitted && (decide (fixed ≤ q.2) && (RookLayout.solve residual cells).getD false)) = true ↔ _
    rw [h,Option.getD_some,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,RookLayout.solve_exact h]
    apply and_congr_right
    intro ok
    unfold residual fixed
    rw [branch_edges ok]
    exact (paid_split (List.nodup_dedup _)).symm

theorem all_choices_exact {q : WeightedQuery} {cut : List Nat} {cs : RookLayout.Layout}
    (good : clique q.1.1 cut = true) (cert : FitsLayout (Pivot.drop q.1.1 cut) cs) :
    (choices cut).any (decideBranch q cut cs) = true ↔ weightedWithin q := by
  constructor
  · intro h
    obtain ⟨omitted,_,accepted⟩ := List.any_eq_true.mp h
    obtain ⟨_,s,hs,price,_⟩ := (branch_exact cert omitted).mp accepted
    exact ⟨s,hs,price⟩
  · rintro ⟨s,hit,budget⟩
    obtain ⟨omitted,seen,legal,selected⟩ := paid_for_cover good hit
    exact List.any_eq_true.mpr ⟨omitted,seen,(branch_exact cert omitted).mpr ⟨legal,s,hit,budget,selected⟩⟩

private theorem checked_fits {g : Edges} {cs : RookLayout.Layout} (valid : RookLayout.check g cs = true) :
    FitsLayout g cs := by
  have good := RookLayout.check_good valid
  exact ⟨good.1,good.2.1,fun _ he => RookLayout.checked_input valid he,
    fun _ ha _ hb hit => RookLayout.checked_conflict valid ha hb hit⟩

def prepare (g : Edges) : Option RookLayout.Layout :=
  (RookRecovery.recover g).bind fun cs =>
    let layout := RookLayout.dense cs
    if RookLayout.check g layout then some layout else none

theorem prepare_exact {g : Edges} {cs : RookLayout.Layout} (built : prepare g = some cs) : FitsLayout g cs := by
  cases recovered : RookRecovery.recover g with
  | none => simp [prepare,recovered] at built
  | some raw =>
    by_cases ok : RookLayout.check g (RookLayout.dense raw) = true
    · have same : RookLayout.dense raw = cs := by simpa [prepare,recovered,ok] using built
      exact same ▸ checked_fits ok
    · simp [prepare,recovered,ok] at built

theorem prepare_available {g : Edges} {cs : RookLayout.Layout} (fits : FitsLayout g cs) :
    (prepare g).isSome = true := by
  obtain ⟨new,recovered,fitting⟩ := RookRecovery.recover_available fits
  simp [prepare,recovered,RookLayout.dense_check fitting]

def attempt (q : WeightedQuery) (cut : List Nat) : Option Bool :=
  if clique q.1.1 cut then
    (prepare (Pivot.drop q.1.1 cut)).map fun cs => (choices cut).any (decideBranch q cut cs)
  else none

theorem attempt_exact {q : WeightedQuery} {cut : List Nat} {b : Bool} (answer : attempt q cut = some b) :
    b = true ↔ weightedWithin q := by
  by_cases good : clique q.1.1 cut = true
  · cases built : prepare (Pivot.drop q.1.1 cut) with
    | none => simp [attempt,good,built] at answer
    | some cs =>
      have equal : (choices cut).any (decideBranch q cut cs) = b := by simpa [attempt,good,built] using answer
      exact equal ▸ all_choices_exact good (prepare_exact built)
  · simp [attempt,good] at answer

theorem attempt_available {q : WeightedQuery} {cut : List Nat} {cs : RookLayout.Layout}
    (good : clique q.1.1 cut = true) (fits : FitsLayout (Pivot.drop q.1.1 cut) cs) :
    (attempt q cut).isSome = true := by
  have available := prepare_available fits
  cases built : prepare (Pivot.drop q.1.1 cut) <;> simp_all [attempt]

def cuts (g : Edges) : List (List Nat) := [] :: ((vertices g).map (fun v => [v]) ++ RookRecovery.stars g)

def solve (q : WeightedQuery) : Option Bool := (cuts q.1.1).findSome? (attempt q)

theorem solve_exact {q : WeightedQuery} {b : Bool} (answer : solve q = some b) : b = true ↔ weightedWithin q := by
  obtain ⟨_,_,h⟩ := List.exists_of_findSome?_eq_some answer
  exact attempt_exact h

theorem solve_recognizes (q : WeightedQuery) : (solve q).isSome = true ↔
    ∃ cut ∈ cuts q.1.1, clique q.1.1 cut = true ∧ ∃ cs, FitsLayout (Pivot.drop q.1.1 cut) cs := by
  constructor
  · cases solved : solve q with
    | none => simp
    | some b =>
      intro _
      obtain ⟨cut,here,answer⟩ := List.exists_of_findSome?_eq_some solved
      have good : clique q.1.1 cut = true := by
        by_contra no
        simp [attempt,no] at answer
      cases built : prepare (Pivot.drop q.1.1 cut) with
      | none => simp [attempt,good,built] at answer
      | some cs => exact ⟨cut,here,good,cs,prepare_exact built⟩
  · rintro ⟨cut,here,good,cs,fits⟩
    have tried := attempt_available good fits
    cases result : solve q with
    | none =>
      have noneHere := List.findSome?_eq_none_iff.mp result cut here
      simp [noneHere] at tried
    | some b => rfl

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookCliqueCut
