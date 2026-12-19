import ResidualProbeSharedSeedPairCoverPlateau

/-! A bounded interior can share one cost table across an unrestricted boundary. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverPlateau

open Cslib.Logic.PL Cslib.Complexity
open TwinQuotient (WeightedQuery readWeight weightedWithin)

abbrev CostRows := List (List Nat × Nat)

def listScore (table : Edges) (xs : List Nat) : Nat := (xs.map (readWeight table)).sum

theorem listScore_eq (table : Edges) {xs : List Nat} (h : xs.Nodup) :
    listScore table xs = score table xs.toFinset := by
  exact (List.sum_toFinset (readWeight table) h).symm

def costRows (cap : Nat) (q : WeightedQuery) (xs : List Nat) : CostRows :=
  let localEdges := inner q.1.1 xs
  ((Pendant.alternatives cap xs).filter (Pendant.hits localEdges)).map
    fun s => (s,listScore q.1.2 s)

theorem costRows_bound {cap : Nat} {q : WeightedQuery} {xs : List Nat} (fit : xs.length ≤ cap) :
    (costRows cap q xs).length ≤ 2^xs.length := by
  unfold costRows
  rw [List.length_map]
  exact (List.length_filter_le ..).trans_eq (by
    rw [Pendant.alternatives_complete fit,List.length_sublists'])

def eligibleCosts (rs : CostRows) (forced : List Nat) : List Nat :=
  (rs.filter fun p => forced.all p.1.contains).map Prod.snd

def minFold (ns : List Nat) (initial : Nat) : Nat := ns.foldl min initial

def readCost (rs : CostRows) (initial : Nat) (forced : List Nat) : Nat :=
  minFold (eligibleCosts rs forced) initial

theorem minFold_spec (ns : List Nat) (initial : Nat) :
    minFold ns initial ∈ initial :: ns ∧ ∀ x ∈ initial :: ns, minFold ns initial ≤ x := by
  induction ns generalizing initial with
  | nil => simp [minFold]
  | cons n ns ih =>
    change minFold ns (min initial n) ∈ initial :: n :: ns ∧
      ∀ x ∈ initial :: n :: ns, minFold ns (min initial n) ≤ x
    obtain ⟨there,bound⟩ := ih (min initial n)
    have first := bound _ (List.mem_cons_self ..)
    refine ⟨?_,?_⟩
    · rcases List.mem_cons.mp there with h | tail
      · rcases Nat.le_total initial n with le | le
        · rw [h,Nat.min_eq_left le]
          exact List.mem_cons_self ..
        · rw [h,Nat.min_eq_right le]
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | more
      · exact first.trans (Nat.min_le_left ..)
      · rcases List.mem_cons.mp more with rfl | tail
        · exact first.trans (Nat.min_le_right ..)
        · exact bound _ (List.mem_cons_of_mem _ tail)

theorem eligible_exact {cap : Nat} {q : WeightedQuery} {xs forced : List Nat} {cost : Nat}
    (distinct : xs.Nodup) (fit : xs.length ≤ cap) :
    cost ∈ eligibleCosts (costRows cap q xs) forced ↔
      ∃ s, LocalCover q.1.1 xs forced.toFinset s ∧ score q.1.2 s = cost := by
  simp only [eligibleCosts,costRows,Pendant.alternatives_complete fit,List.mem_map,List.mem_filter,List.mem_sublists',
    List.all_eq_true,List.contains_iff_mem,Pendant.hits_exact]
  constructor
  · rintro ⟨p,⟨⟨s,⟨sub,hit⟩,rfl⟩,must⟩,rfl⟩
    exact ⟨s.toFinset,⟨fun _ h => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp h)),
      fun x hx => List.mem_toFinset.mpr (must x (List.mem_toFinset.mp hx)),hit⟩,
      (listScore_eq _ (sub.nodup distinct)).symm⟩
  · rintro ⟨s,⟨legal,must,hit⟩,rfl⟩
    classical
    let chosen := xs.filter fun x => decide (x ∈ s)
    have same : chosen.toFinset = s := by
      ext x
      simp only [chosen,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (legal h),h⟩⟩
    refine ⟨(chosen,listScore q.1.2 chosen),⟨⟨chosen,⟨List.filter_sublist,same ▸ hit⟩,rfl⟩,?_⟩,?_⟩
    · intro x hx
      exact List.mem_toFinset.mp (same.symm ▸ must (List.mem_toFinset.mpr hx))
    · rw [listScore_eq _ (distinct.filter _),same]

theorem readCost_exact {cap : Nat} {q : WeightedQuery} {xs forced : List Nat}
    (distinct : xs.Nodup) (fit : xs.length ≤ cap) (legal : forced ⊆ xs) :
    LocalMin q.1.1 q.1.2 xs forced.toFinset
      (readCost (costRows cap q xs) (listScore q.1.2 xs) forced) := by
  let costs := eligibleCosts (costRows cap q xs) forced
  obtain ⟨chosen,lower⟩ := minFold_spec costs (listScore q.1.2 xs)
  have spec (n : Nat) : n ∈ costs ↔
      ∃ s, LocalCover q.1.1 xs forced.toFinset s ∧ score q.1.2 s = n :=
    eligible_exact distinct fit
  have initial : listScore q.1.2 xs ∈ costs := by
    apply (spec _).mpr
    refine ⟨xs.toFinset,⟨fun _ h => h,fun _ h => List.mem_toFinset.mpr (legal (List.mem_toFinset.mp h)),
      ?_⟩,(listScore_eq _ distinct).symm⟩
    intro e he
    exact .inl (List.mem_toFinset.mpr (mem_inner.mp he).2.1)
  have winner : minFold costs (listScore q.1.2 xs) ∈ costs :=
    (List.mem_cons.mp chosen).elim (fun h => by rw [h]; exact initial) id
  exact ⟨(spec _).mp winner,fun s hs => lower _ (List.mem_cons_of_mem _ ((spec _).mpr ⟨s,hs,rfl⟩))⟩

abbrev Observation := (Nat × Nat) × Bool
abbrev Inputs := (Edges × List Nat) × (CostRows × Nat)

def highCost (p : Inputs) : Nat :=
  readCost p.2.1 p.2.2 (allNeed p.1.1 p.1.2)

def checkCosts (p : Inputs × Nat) : Observation :=
  ((readCost p.1.2.1 p.1.2.2 [],p.2),(ports p.1.1.1 p.1.1.2).all fun z =>
    readCost p.1.2.1 p.1.2.2 (need p.1.1.1 p.1.1.2 z) == p.2)

def summarize (p : Inputs) : Observation := checkCosts (p,highCost p)

def prepare (cap : Nat) (q : WeightedQuery) (xs : List Nat) : Inputs :=
  ((q.1.1,xs),(costRows cap q xs,listScore q.1.2 xs))

def observe (cap : Nat) (q : WeightedQuery) (xs : List Nat) : Observation :=
  summarize (prepare cap q xs)

theorem observe_exact {cap : Nat} {q : WeightedQuery} {xs : List Nat}
    (distinct : xs.Nodup) (fit : xs.length ≤ cap) (passes : (observe cap q xs).2 = true) :
    Plateau q.1.1 q.1.2 xs (observe cap q xs).1.1 (observe cap q xs).1.2 := by
  have low := readCost_exact (q := q) (forced := []) distinct fit (List.nil_subset _)
  have high := readCost_exact (q := q) (forced := allNeed q.1.1 xs) distinct fit
    (fun _ h => (mem_allNeed.mp h).1)
  refine ⟨low,high,?_⟩
  intro z hz
  have exactOne := readCost_exact (q := q) (forced := need q.1.1 xs z) distinct fit
    (fun _ h => (mem_need.mp h).1)
  have eq := beq_iff_eq.mp (List.all_eq_true.mp passes z hz)
  change readCost (costRows cap q xs) (listScore q.1.2 xs) (need q.1.1 xs z) =
    readCost (costRows cap q xs) (listScore q.1.2 xs) (allNeed q.1.1 xs) at eq
  change LocalMin q.1.1 q.1.2 xs (need q.1.1 xs z).toFinset
    (readCost (costRows cap q xs) (listScore q.1.2 xs) (allNeed q.1.1 xs))
  rw [← eq]
  exact exactOne

def offer (cap : Nat) (q : WeightedQuery) (region : List Nat) : Option WeightedQuery :=
  let xs := region.dedup
  if 2 ≤ xs.length && xs.length ≤ cap then
    let obs := observe cap q xs
    if obs.2 then
      some (if obs.1.1 ≤ q.2 then reduced q xs (xs.headD 0) obs.1.1 obs.1.2 else WeightedTwins.rejected)
    else none
  else none

theorem offer_exact {cap : Nat} {q after : WeightedQuery} {region : List Nat}
    (h : offer cap q region = some after) :
    weightedWithin q ↔ weightedWithin after := by
  let xs := region.dedup
  let obs := observe cap q xs
  change (if 2 ≤ xs.length && xs.length ≤ cap then
        if obs.2 then some (if obs.1.1 ≤ q.2 then reduced q xs (xs.headD 0) obs.1.1 obs.1.2
          else WeightedTwins.rejected)
        else none
      else none) = some after at h
  split at h <;> rename_i size
  · have fits : 2 ≤ xs.length ∧ xs.length ≤ cap := by simpa using size
    split at h <;> rename_i passed
    · have hobs : Plateau q.1.1 q.1.2 xs obs.1.1 obs.1.2 :=
        observe_exact (List.nodup_dedup _) fits.2 passed
      have inside : xs.headD 0 ∈ xs := by
        cases list : xs with
        | nil => simp [list] at fits
        | cons a tail => simp
      rw [← Option.some.inj h,reduction_exact q inside hobs]
      by_cases room : obs.1.1 ≤ q.2
      · simp [room]
      · simp [room,WeightedTwins.rejected_false]
    · contradiction
  · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverPlateau
