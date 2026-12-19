import ResidualProbeSharedSeedPairCoverRookCliqueCut

/-! Price each clique state once so disconnected regions need no shared budget search. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookComponentPrice

open CoverPlateau (score listScore listScore_eq minFold minFold_spec)
open TwinQuotient (weightedWithin)
open RookCliqueCut (choices paid outside loopFree clip clique decideBranch prepare cuts)
open RookLayout (FitsLayout)

abbrev Input := Edges × Edges

def layoutPrice (weights : Edges) (cs : RookLayout.Layout) : Nat :=
  let dense := RookLayout.dense cs
  RookLayout.total weights dense - RookLayout.optimum weights dense

theorem layout_compare {p : Input} {cs : RookLayout.Layout} (fit : FitsLayout p.1 cs) (budget : Nat) :
    RookLayout.solve (p,budget) cs = some (decide (layoutPrice p.2 cs ≤ budget)) := by
  have checked := RookLayout.dense_check fit
  have bound : RookLayout.total p.2 (RookLayout.dense cs) ≤ RookLayout.optimum p.2 (RookLayout.dense cs) + budget ↔
      layoutPrice p.2 cs ≤ budget := by
    change _ ↔ RookLayout.total p.2 (RookLayout.dense cs) - RookLayout.optimum p.2 (RookLayout.dense cs) ≤ budget
    omega
  simp [RookLayout.solve,RookLayout.decideDense,checked,bound]

def fullPrice (p : Input) : Nat := listScore p.2 (vertices p.1)

private theorem full_affords (p : Input) {budget : Nat} (h : fullPrice p ≤ budget) : weightedWithin (p,budget) := by
  refine ⟨(vertices p.1).toFinset,?_,?_⟩
  · exact fun e he => .inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩))
  · change score p.2 (vertices p.1).toFinset ≤ budget
    have distinct : (vertices p.1).Nodup := List.nodup_dedup _
    rw [← listScore_eq _ distinct]
    exact h

def branchPrice (p : Input) (cut : List Nat) (cs : RookLayout.Layout) (omitted : Option Nat) : Nat :=
  if loopFree p.1 omitted then
    let forced := outside p.1 cut omitted
    listScore p.2 (paid cut forced omitted) + layoutPrice p.2 (clip cs forced)
  else fullPrice p

theorem branch_compare {p : Input} {cut : List Nat} {cs : RookLayout.Layout} {omitted : Option Nat}
    (fit : FitsLayout (Pivot.drop p.1 cut) cs) (ok : loopFree p.1 omitted = true) (budget : Nat) :
    branchPrice p cut cs omitted ≤ budget ↔ decideBranch (p,budget) cut cs omitted = true := by
  let forced := outside p.1 cut omitted
  let fixed := listScore p.2 (paid cut forced omitted)
  have sub := layout_compare (p := (Pivot.drop (Pivot.drop p.1 cut) forced,p.2))
    (RookCliqueCut.clip_fits fit forced) (budget - fixed)
  change (if loopFree p.1 omitted then fixed + layoutPrice p.2 (clip cs forced) else fullPrice p) ≤ budget ↔
    (loopFree p.1 omitted && (decide (fixed ≤ budget) &&
      (RookLayout.solve ((Pivot.drop (Pivot.drop p.1 cut) forced,p.2),budget-fixed) (clip cs forced)).getD false)) = true
  rw [ok,sub,Option.getD_some]
  simp only [ite_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

def replay (p : Input) (cut : List Nat) (cs : RookLayout.Layout) : Nat :=
  minFold ((choices cut).map (branchPrice p cut cs)) (fullPrice p)

theorem replay_exact {p : Input} {cut : List Nat} {cs : RookLayout.Layout}
    (good : clique p.1 cut = true) (fit : FitsLayout (Pivot.drop p.1 cut) cs) (budget : Nat) :
    replay p cut cs ≤ budget ↔ weightedWithin (p,budget) := by
  obtain ⟨somePrice,minimum⟩ := minFold_spec ((choices cut).map (branchPrice p cut cs)) (fullPrice p)
  have old := RookCliqueCut.all_choices_exact (q := (p,budget)) good fit
  constructor
  · intro enough
    rcases List.mem_cons.mp somePrice with full | branch
    · exact full_affords p (full.symm ▸ enough)
    · obtain ⟨omitted,listed,value⟩ := List.mem_map.mp branch
      have bound : branchPrice p cut cs omitted ≤ budget := value.symm ▸ enough
      by_cases ok : loopFree p.1 omitted = true
      · exact old.mp (List.any_eq_true.mpr ⟨omitted,listed,(branch_compare fit ok budget).mp bound⟩)
      · exact full_affords p (by simpa [branchPrice,ok] using bound)
  · intro covered
    obtain ⟨omitted,listed,passed⟩ := List.any_eq_true.mp (old.mpr covered)
    have ok := ((RookCliqueCut.branch_exact (q := (p,budget)) fit omitted).mp passed).1
    have bound := (branch_compare fit ok budget).mpr passed
    exact (minimum _ (List.mem_cons_of_mem _ (List.mem_map_of_mem listed))).trans bound

def quote (p : Input) (cut : List Nat) : Option Nat :=
  if clique p.1 cut then (prepare (Pivot.drop p.1 cut)).map (replay p cut) else none

theorem quote_none {p : Input} {cut : List Nat} (budget : Nat) :
    quote p cut = none ↔ RookCliqueCut.attempt (p,budget) cut = none := by
  cases good : clique p.1 cut <;> cases built : prepare (Pivot.drop p.1 cut) <;>
    simp [quote,RookCliqueCut.attempt,good,built]

theorem quote_exact {p : Input} {cut : List Nat} {cost : Nat} (h : quote p cut = some cost) (budget : Nat) :
    cost ≤ budget ↔ weightedWithin (p,budget) := by
  by_cases good : clique p.1 cut = true
  · cases built : prepare (Pivot.drop p.1 cut) with
    | none => simp [quote,good,built] at h
    | some cs =>
      have value : replay p cut cs = cost := by simpa [quote,good,built] using h
      exact value ▸ replay_exact good (RookCliqueCut.prepare_exact built) budget
  · simp [quote,good] at h

def localMinimum (p : Input) : Option Nat := (cuts p.1).findSome? (quote p)

theorem local_none (p : Input) (budget : Nat) :
    localMinimum p = none ↔ RookCliqueCut.solve (p,budget) = none := by
  simp only [localMinimum,RookCliqueCut.solve,List.findSome?_eq_none_iff,quote_none budget]

theorem local_exact {p : Input} {cost : Nat} (h : localMinimum p = some cost) (budget : Nat) :
    cost ≤ budget ↔ weightedWithin (p,budget) := by
  obtain ⟨_,_,quoted⟩ := List.exists_of_findSome?_eq_some h
  exact quote_exact quoted budget

structure Exact (p : Input) (n : Nat) : Prop where
  witness : ∃ s : Finset Nat, s ⊆ (vertices p.1).toFinset ∧ edgeCover p.1 s ∧ score p.2 s = n
  lower : ∀ s : Finset Nat, edgeCover p.1 s → n ≤ score p.2 s

private theorem restricted_cover {g : Edges} {s : Finset Nat} (covers : edgeCover g s) :
    edgeCover g (s ∩ (vertices g).toFinset) := by
  intro e he
  exact (covers e he).imp
    (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
    (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)

theorem Exact.within {p : Input} {cost : Nat} (h : Exact p cost) (budget : Nat) :
    cost ≤ budget ↔ weightedWithin (p,budget) := by
  constructor
  · intro enough
    obtain ⟨s,_,hit,value⟩ := h.witness
    refine ⟨s,hit,?_⟩
    change score p.2 s ≤ budget
    rw [value]
    exact enough
  · rintro ⟨s,hit,bound⟩
    exact (h.lower s hit).trans bound

theorem local_optimum {p : Input} {cost : Nat} (h : localMinimum p = some cost) : Exact p cost := by
  have lower (s : Finset Nat) (hit : edgeCover p.1 s) : cost ≤ score p.2 s :=
    (local_exact h _).mpr ⟨s,hit,Nat.le_refl _⟩
  obtain ⟨s,hit,bound⟩ := (local_exact h cost).mp (Nat.le_refl _)
  have reduced := restricted_cover hit
  have monotone : score p.2 (s ∩ (vertices p.1).toFinset) ≤ score p.2 s :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_left
  exact ⟨⟨_,Finset.inter_subset_right,reduced,Nat.le_antisymm (monotone.trans bound) (lower _ reduced)⟩,lower⟩

theorem append_optimum {g h weights : Edges} {a b : Nat}
    (apart : Disjoint (vertices g).toFinset (vertices h).toFinset)
    (left : Exact (g,weights) a) (right : Exact (h,weights) b) : Exact (g ++ h,weights) (a+b) := by
  obtain ⟨s,sInside,sHit,sCost⟩ := left.witness
  obtain ⟨t,tInside,tHit,tCost⟩ := right.witness
  have dis : Disjoint s t := apart.mono sInside tInside
  have toWhole {e : Edges} (sub : e ⊆ g ++ h) : (vertices e).toFinset ⊆ (vertices (g ++ h)).toFinset :=
    fun _ hx => List.mem_toFinset.mpr (Pivot.vertices_mono sub (List.mem_toFinset.mp hx))
  refine ⟨⟨s ∪ t,Finset.union_subset (sInside.trans (toWhole (fun _ e => List.mem_append_left _ e)))
    (tInside.trans (toWhole (fun _ e => List.mem_append_right _ e))),?_,?_⟩,?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim
      (fun v => (sHit _ v).imp (Finset.mem_union_left _) (Finset.mem_union_left _))
      (fun v => (tHit _ v).imp (Finset.mem_union_right _) (Finset.mem_union_right _))
  · change score weights (s ∪ t) = a+b
    exact (Finset.sum_union dis).trans (congrArg₂ (· + ·) sCost tCost)
  · intro all covers
    let names := (vertices g).toFinset
    have hG : edgeCover g (all ∩ names) := restricted_cover (fun e he => covers e (List.mem_append_left _ he))
    have hH : edgeCover h (all \ names) := by
      intro e he
      have disjoint v (hv : v ∈ vertices h) : v ∉ names := fun x =>
        Finset.disjoint_left.mp apart x (List.mem_toFinset.mpr hv)
      exact (covers _ (List.mem_append_right _ he)).imp
        (fun hv => Finset.mem_sdiff.mpr ⟨hv,disjoint _ (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
        (fun hv => Finset.mem_sdiff.mpr ⟨hv,disjoint _ (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
    have sum : score weights (all \ names) + score weights (all ∩ names) = score weights all := by
      unfold score
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter all names),Finset.sdiff_union_inter]
    have lower : a + b ≤ score weights (all ∩ names) + score weights (all \ names) :=
      Nat.add_le_add (left.lower _ hG) (right.lower _ hH)
    change a + b ≤ score weights all
    omega

theorem sum_optima {groups : List Edges} {weights : Edges} {cost : Nat}
    (apart : groups.Pairwise fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset)
    (h : Components.sumCosts (groups.map fun g => localMinimum (g,weights)) = some cost) :
    Exact (groups.flatten,weights) cost := by
  induction groups generalizing cost with
  | nil =>
    have zero : 0 = cost := by simpa [Components.sumCosts] using h
    subst cost
    exact ⟨⟨∅,Finset.empty_subset _,by simp [edgeCover],by simp [score]⟩,fun _ _ => Nat.zero_le _⟩
  | cons first rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    have disjoint : Disjoint (vertices first).toFinset (vertices rest.flatten).toFinset := by
      refine Finset.disjoint_left.mpr fun v here later => ?_
      obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp later)
      obtain ⟨block,hb,edge⟩ := List.mem_flatten.mp he
      exact Finset.disjoint_left.mp (head block hb) here
        (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,edge,side⟩))
    rw [List.map_cons,Components.sum_costs_cons] at h
    cases found : localMinimum (first,weights) with
    | none => simp [found] at h
    | some n =>
      cases next : Components.sumCosts (rest.map fun g => localMinimum (g,weights)) with
      | none => simp [found,next] at h
      | some m =>
        have eq : n+m = cost := by simpa [found,next] using h
        exact eq ▸ append_optimum disjoint (local_optimum found) (ih tail next)

def minimum (p : Input) : Option Nat :=
  Components.sumCosts ((Components.split p.1).map fun g => localMinimum (g,p.2))

theorem minimum_exact {p : Input} {cost : Nat} (h : minimum p = some cost) : Exact p cost := by
  have exactParts := sum_optima (Components.split_disjoint p.1) h
  have same (s : Finset Nat) : edgeCover (Components.split p.1).flatten s ↔ edgeCover p.1 s := by
    simp only [edgeCover,Components.split_edges]
  obtain ⟨s,inside,hit,price⟩ := exactParts.witness
  have sameVertex := Pivot.vertices_mono (fun e he => (Components.split_edges p.1 e).mp he)
  exact ⟨⟨s,fun _ h => List.mem_toFinset.mpr (sameVertex (List.mem_toFinset.mp (inside h))),
    (same s).mp hit,price⟩,fun t ht => exactParts.lower t ((same t).mpr ht)⟩

theorem minimum_none (p : Input) (budget : Nat) : minimum p = none ↔
    ∃ g ∈ Components.split p.1, RookCliqueCut.solve ((g,p.2),budget) = none := by
  simp only [minimum,Components.sum_costs_none,List.mem_map,local_none _ budget]

def solve (q : TwinQuotient.WeightedQuery) : Option Bool := (minimum q.1).map (fun n => decide (n ≤ q.2))

theorem solve_exact {q : TwinQuotient.WeightedQuery} {b : Bool} (answer : solve q = some b) :
    b = true ↔ weightedWithin q := by
  rcases q with ⟨p,budget⟩
  cases result : minimum p with
  | none => simp [solve,result] at answer
  | some c =>
    have eq : decide (c ≤ budget) = b := by simpa [solve,result] using answer
    simp only [← eq,decide_eq_true_eq]
    exact (minimum_exact result).within budget

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookComponentPrice
