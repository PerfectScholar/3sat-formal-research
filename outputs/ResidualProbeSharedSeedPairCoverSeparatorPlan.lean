import ResidualProbeSharedSeedPairCoverSeparator

/-! Search using component sizes, then compile factors only for the selected cut. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverSeparator

open Cslib.Logic.PL Cslib.Complexity
open CoverPlateau (LocalCover LocalMin demand score listScore minFold)
open CoverAdditive (Factors keptOutside)
open TwinQuotient (WeightedQuery weightedWithin)

abbrev Plan := (List Nat × Edges) × Factors

def screen (cap : Nat) (g : Edges) (region cut : List Nat) : Bool :=
  (CoverAdditive.parts g (remaining region cut.dedup).dedup).all fun p => decide (p.length ≤ cap)

def firstCut (width cap : Nat) (g : Edges) (region : List Nat) : Option (List Nat) :=
  (CoverPlateau.regions width region.dedup).find? (screen cap g region)

theorem region_shape {width : Nat} {names xs : List Nat}
    (h : xs ∈ CoverPlateau.regions width names) : xs ⊆ names ∧ xs.length ≤ width := by
  induction width generalizing xs with
  | zero =>
    have eq := List.mem_singleton.mp h
    subst xs
    exact ⟨List.nil_subset _,le_rfl⟩
  | succ k ih =>
    rcases List.mem_cons.mp h with eq | there
    · subst xs
      exact ⟨List.nil_subset _,Nat.zero_le _⟩
    · obtain ⟨v,hv,chunk⟩ := List.mem_flatMap.mp there
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp chunk
      obtain ⟨legal,fit⟩ := ih ht
      exact ⟨fun _ member => (List.mem_cons.mp member).elim (fun eq => eq ▸ hv) (fun h => legal h),
        Nat.succ_le_succ fit⟩

theorem firstCut_some {width cap : Nat} {g : Edges} {region cut : List Nat}
    (found : firstCut width cap g region = some cut) :
    cut ⊆ region ∧ cut.length ≤ width ∧ screen cap g region cut = true := by
  obtain ⟨within,fit⟩ := region_shape (List.mem_of_find?_eq_some found)
  exact ⟨fun _ h => List.mem_dedup.mp (within h),fit,List.find?_some found⟩

theorem firstCut_none {width cap : Nat} {g : Edges} {region : List Nat} :
    firstCut width cap g region = none ↔
      ∀ cut ⊆ region, cut.length ≤ width → screen cap g region cut = false := by
  rw [firstCut,List.find?_eq_none]
  constructor
  · intro missed cut legal fit
    have member := CoverPlateau.regions_complete (fun _ h => List.mem_dedup.mpr (legal h)) fit
    exact Bool.eq_false_iff.mpr (missed cut member)
  · intro missed cut member yes
    obtain ⟨within,fit⟩ := region_shape member
    have no := missed cut (fun _ h => List.mem_dedup.mp (within h)) fit
    simp [no] at yes

def cacheAt (cap : Nat) (q : WeightedQuery) (region cut : List Nat) : Option Plan :=
  (CoverAdditive.compile cap q (remaining region cut.dedup)).map fun fs =>
    ((cut.dedup,retained q.1.1 region cut.dedup),fs)

theorem cacheAt_screen (cap : Nat) (q : WeightedQuery) (region cut : List Nat) :
    (cacheAt cap q region cut).isSome = screen cap q.1.1 region cut := by
  cases h : (CoverAdditive.parts q.1.1 (remaining region cut.dedup).dedup).all
      (fun p => decide (p.length ≤ cap)) <;> simp [cacheAt,CoverAdditive.compile,screen,h]

def compile (width cap : Nat) (q : WeightedQuery) (region : List Nat) : Option Plan :=
  (firstCut width cap q.1.1 region).elim none (cacheAt cap q region)

structure Checked (q : WeightedQuery) (region : List Nat) (width cap : Nat) (plan : Plan) : Prop where
  inside : plan.1.1 ⊆ region
  unique : plan.1.1.Nodup
  widthOK : plan.1.1.length ≤ width
  retainedOK : plan.1.2 = retained q.1.1 region plan.1.1
  cached : CoverAdditive.compile cap q (remaining region plan.1.1) = some plan.2

theorem compile_checked {width cap : Nat} {q : WeightedQuery} {region : List Nat} {p : Plan}
    (built : compile width cap q region = some p) : Checked q region width cap p := by
  cases found : firstCut width cap q.1.1 region with
  | none => simp [compile,found] at built
  | some cut =>
    have offer : cacheAt cap q region cut = some p := by simpa [compile,found] using built
    obtain ⟨legal,fit,_⟩ := firstCut_some found
    cases cache : CoverAdditive.compile cap q (remaining region cut.dedup) with
    | none => simp [cacheAt,cache] at offer
    | some fs =>
      have eq : ((cut.dedup,retained q.1.1 region cut.dedup),fs) = p := by
        simpa [cacheAt,cache] using offer
      rw [← eq]
      exact ⟨fun _ h => legal (List.mem_dedup.mp h),List.nodup_dedup _,
        (List.dedup_sublist _).length_le.trans fit,rfl,cache⟩

theorem compile_none {width cap : Nat} {q : WeightedQuery} {region : List Nat} :
    compile width cap q region = none ↔
      ∀ cut ⊆ region, cut.length ≤ width → screen cap q.1.1 region cut = false := by
  rw [← firstCut_none]
  cases found : firstCut width cap q.1.1 region with
  | none => simp [compile,found]
  | some cut =>
    have passes := (firstCut_some found).2.2
    have works := (cacheAt_screen cap q region cut).trans passes
    simp only [compile,found,Option.elim_some,reduceCtorEq,iff_false]
    intro no
    simp [no] at works

def admitted (p : Plan) (o selected : List Nat) : Bool := Pendant.hits p.1.2 (o ++ selected)

def stateCost (q : WeightedQuery) (p : Plan) (o selected : List Nat) : Nat :=
  listScore q.1.2 selected + CoverAdditive.replay q.1.1 (o ++ selected) p.2

def statePrices (width : Nat) (q : WeightedQuery) (p : Plan) (o : List Nat) : List Nat :=
  ((Pendant.alternatives width p.1.1).filter (admitted p o)).map (stateCost q p o)

def replay (width : Nat) (q : WeightedQuery) (region : List Nat) (p : Plan) (o : List Nat) : Nat :=
  minFold (statePrices width q p o) (listScore q.1.2 region.dedup)

theorem state_count {width : Nat} {q : WeightedQuery} {p : Plan} {o : List Nat}
    (fit : p.1.1.length ≤ width) : (statePrices width q p o).length ≤ 2^p.1.1.length := by
  unfold statePrices
  rw [List.length_map]
  exact (List.length_filter_le ..).trans_eq (by rw [Pendant.alternatives_complete fit,List.length_sublists'])

private theorem selected_set {xs : List Nat} (s : Finset Nat) :
    (xs.filter fun x => decide (x ∈ s)).toFinset = s ∩ xs.toFinset := by
  classical
  ext x
  simp [and_comm]

theorem admitted_witness {width cap : Nat} {q : WeightedQuery} {region o chosen : List Nat} {p : Plan}
    (good : Checked q region width cap p) (outside : Disjoint o.toFinset region.toFinset)
    (selected : chosen.Sublist p.1.1) (yes : admitted p o chosen = true) :
    ∃ s, LocalCover q.1.1 region (demand q.1.1 region o.toFinset) s ∧ score q.1.2 s = stateCost q p o chosen := by
  have rest := CoverAdditive.replay_exact (outside := o ++ chosen) good.cached
  obtain ⟨t,ht,price⟩ := rest.exists_cover
  have inside : p.1.1.toFinset ⊆ region.toFinset := fun _ h => List.mem_toFinset.mpr (good.inside (List.mem_toFinset.mp h))
  have chosenIn : chosen.toFinset ⊆ p.1.1.toFinset := fun _ h => List.mem_toFinset.mpr (selected.subset (List.mem_toFinset.mp h))
  have admittedCover := Pendant.hits_exact.mp yes
  rw [List.toFinset_append] at ht
  rw [List.toFinset_append,good.retainedOK] at admittedCover
  refine ⟨chosen.toFinset ∪ t,join_separator inside chosenIn outside admittedCover ht,?_⟩
  have dis : Disjoint chosen.toFinset t := by
    refine Finset.disjoint_left.mpr fun x hx tx => ?_
    have belongs := ht.1 tx
    rw [remaining_set] at belongs
    exact (Finset.mem_sdiff.mp belongs).2 (chosenIn hx)
  unfold stateCost
  rw [CoverPlateau.listScore_eq _ (selected.nodup good.unique),← price]
  exact Finset.sum_union dis

theorem replay_exact {width cap : Nat} {q : WeightedQuery} {region o : List Nat} {p : Plan}
    (good : Checked q region width cap p) (outside : Disjoint o.toFinset region.toFinset) :
    LocalMin q.1.1 q.1.2 region (demand q.1.1 region o.toFinset) (replay width q region p o) := by
  classical
  let fallback := listScore q.1.2 region.dedup
  let prices := statePrices width q p o
  obtain ⟨choice,lower⟩ := CoverPlateau.minFold_spec prices fallback
  refine ⟨?_,?_⟩
  · rcases List.mem_cons.mp choice with eq | there
    · have same : region.dedup.toFinset = region.toFinset := by ext x; simp
      have costs := CoverPlateau.listScore_eq q.1.2 (List.nodup_dedup region)
      rw [same] at costs
      refine ⟨region.toFinset,⟨Finset.Subset.rfl,?_,?_⟩,?_⟩
      · exact fun _ h => List.mem_toFinset.mpr (CoverPlateau.mem_demand.mp h).1
      · exact fun e he => .inl (List.mem_toFinset.mpr (CoverPlateau.mem_inner.mp he).2.1)
      · change score q.1.2 region.toFinset = minFold prices fallback
        rw [eq]
        exact costs.symm
    · obtain ⟨chosen,hc,same⟩ := List.mem_map.mp there
      obtain ⟨listed,passes⟩ := List.mem_filter.mp hc
      have sub := List.mem_sublists'.mp ((Pendant.alternatives_complete good.widthOK) ▸ listed)
      obtain ⟨s,hs,value⟩ := admitted_witness good outside sub passes
      exact ⟨s,hs,value.trans same⟩
  · intro s hs
    let chosen := p.1.1.filter fun x => decide (x ∈ s)
    have choiceEq : chosen.toFinset = s ∩ p.1.1.toFinset := selected_set s
    have sub : chosen.Sublist p.1.1 := List.filter_sublist
    have ⟨outer,inner⟩ := split_separator (cut := p.1.1) outside hs
    have valid : admitted p o chosen = true := by
      apply Pendant.hits_exact.mpr
      rw [List.toFinset_append,choiceEq,good.retainedOK]
      exact outer
    have priceKnown := CoverAdditive.replay_exact (outside := o ++ chosen) good.cached
    rw [List.toFinset_append,choiceEq] at priceKnown
    have lowerBranch := priceKnown.lower _ inner
    have admittedPrice : stateCost q p o chosen ∈ prices :=
      List.mem_map.mpr ⟨chosen,List.mem_filter.mpr
        ⟨(Pendant.alternatives_complete good.widthOK).symm ▸ List.mem_sublists'.mpr sub,valid⟩,rfl⟩
    apply (lower _ (List.mem_cons_of_mem _ admittedPrice)).trans
    unfold stateCost
    rw [CoverPlateau.listScore_eq _ (sub.nodup good.unique),choiceEq,separator_score _ hs.1]
    exact Nat.add_le_add_left lowerBranch _

def minimumAt (width cap : Nat) (q : WeightedQuery) (region picked : List Nat) : Option Nat :=
  (compile width cap q region).map fun p => replay width q region p (keptOutside region picked)

theorem minimumAt_exact {width cap : Nat} {q : WeightedQuery} {region picked : List Nat} {cost : Nat}
    (result : minimumAt width cap q region picked = some cost) :
    LocalMin q.1.1 q.1.2 region (demand q.1.1 region (keptOutside region picked).toFinset) cost := by
  cases found : compile width cap q region with
  | none => simp [minimumAt,found] at result
  | some p =>
    have eq : replay width q region p (keptOutside region picked) = cost := by
      simpa [minimumAt,found] using result
    exact eq ▸ replay_exact (compile_checked found) (CoverAdditive.keptOutside_disjoint region picked)

def solve (width cap : Nat) (q : WeightedQuery) : Option Bool :=
  (minimumAt width cap q (vertices q.1.1) []).map fun cost => decide (cost ≤ q.2)

theorem solve_exact {width cap : Nat} {q : WeightedQuery} {answer : Bool}
    (result : solve width cap q = some answer) : answer = true ↔ weightedWithin q := by
  cases found : minimumAt width cap q (vertices q.1.1) [] with
  | none => simp [solve,found] at result
  | some cost =>
    have eq : decide (cost ≤ q.2) = answer := by simpa [solve,found] using result
    rw [← eq,decide_eq_true_eq]
    have best := minimumAt_exact found
    have equivalence (s : Finset Nat) :
        edgeCover (CoverPlateau.inner q.1.1 (vertices q.1.1)) s ↔ edgeCover q.1.1 s := by
      constructor
      · intro hit e he
        exact hit e (CoverPlateau.mem_inner.mpr
          ⟨he,vertices_iff.mpr ⟨e,he,.inl rfl⟩,vertices_iff.mpr ⟨e,he,.inr rfl⟩⟩)
      · intro hit e he
        exact hit e (CoverPlateau.mem_inner.mp he).1
    constructor
    · intro bound
      obtain ⟨s,good,price⟩ := best.exists_cover
      exact ⟨s,(equivalence s).mp good.2.2,by rwa [← price] at bound⟩
    · rintro ⟨s,all,limit⟩
      let short := s ∩ (vertices q.1.1).toFinset
      have hit : edgeCover (CoverPlateau.inner q.1.1 (vertices q.1.1)) short := by
        apply (equivalence short).mpr
        intro e he
        exact (all e he).imp
          (fun a => Finset.mem_inter.mpr ⟨a,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
          (fun b => Finset.mem_inter.mpr ⟨b,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
      have empty : demand q.1.1 (vertices q.1.1) (keptOutside (vertices q.1.1) []).toFinset ⊆ short := by
        intro x hx
        obtain ⟨_,z,hz,_,_⟩ := CoverPlateau.mem_demand.mp hx
        exact ((CoverPlateau.mem_ports.mp hz).1 (List.mem_filter.mp hz).1).elim
      exact (best.lower short ⟨Finset.inter_subset_right,empty,hit⟩).trans
        ((Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans limit)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverSeparator
