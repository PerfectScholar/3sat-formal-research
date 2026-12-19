import ResidualProbeSharedSeedPairCoverRookComponentPrice

/-! Compile the component cuts once, then trim those certificates under each outer choice. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookNestedCut

open CoverPlateau (score listScore minFold minFold_spec)
open TwinQuotient (WeightedQuery weightedWithin)
open RookCliqueCut (clique choices outside paid loopFree cuts prepare clip)
open RookComponentPrice (Exact fullPrice)
open RookLayout (FitsLayout)

abbrev ComponentPlan := Edges × List Nat × RookLayout.Layout
abbrev Plan := List ComponentPlan
abbrev CoverInput := RookComponentPrice.Input

def Valid (p : ComponentPlan) : Prop :=
  clique p.1 p.2.1 = true ∧ FitsLayout (Pivot.drop p.1 p.2.1) p.2.2

def offer (g : Edges) (cut : List Nat) : Option ComponentPlan :=
  if clique g cut then (prepare (Pivot.drop g cut)).map (fun cs => (g,cut,cs)) else none

def compileOne (g : Edges) : Option ComponentPlan := (cuts g).findSome? (offer g)

theorem compile_one_exact {g : Edges} {p : ComponentPlan} (answer : compileOne g = some p) :
    p.1 = g ∧ Valid p := by
  obtain ⟨cut,_,found⟩ := List.exists_of_findSome?_eq_some answer
  by_cases ok : clique g cut = true
  · cases ready : prepare (Pivot.drop g cut) with
    | none => simp [offer,ok,ready] at found
    | some cs =>
      have eq : (g,cut,cs) = p := by simpa [offer,ok,ready] using found
      exact eq ▸ ⟨rfl,ok,RookCliqueCut.prepare_exact ready⟩
  · simp [offer,ok] at found

theorem compile_one_none (g weights : Edges) : compileOne g = none ↔
    RookComponentPrice.localMinimum (g,weights) = none := by
  simp only [compileOne,RookComponentPrice.localMinimum,List.findSome?_eq_none_iff]
  apply forall_congr'
  intro cut
  apply imp_congr_right
  intro _
  cases good : clique g cut <;> cases found : prepare (Pivot.drop g cut) <;>
    simp [offer,RookComponentPrice.quote,good,found]

def pack (xs : List (Option ComponentPlan)) : Option Plan :=
  if xs.any Option.isNone then none else some (xs.map fun p => p.getD ([],[],[]))

private theorem pack_cons (a : Option ComponentPlan) (xs : List (Option ComponentPlan)) :
    pack (a :: xs) = a.bind (fun p => (pack xs).map (p :: ·)) := by
  cases a <;> cases h : xs.any Option.isNone <;> simp [pack,h]

theorem pack_none (xs : List (Option ComponentPlan)) : pack xs = none ↔ none ∈ xs := by
  simp [pack,List.any_eq_true,Option.isNone_iff_eq_none]

def compile (g : Edges) : Option Plan := pack ((Components.split g).map compileOne)

private theorem packed_exact {gs : List Edges} {ps : Plan} (h : pack (gs.map compileOne) = some ps) :
    ps.map Prod.fst = gs ∧ ∀ p ∈ ps, Valid p := by
  induction gs generalizing ps with
  | nil =>
    have eq : [] = ps := by simpa [pack] using h
    subst ps
    simp
  | cons g rest ih =>
    rw [List.map_cons,pack_cons] at h
    cases found : compileOne g with
    | none => simp [found] at h
    | some p =>
      cases next : pack (rest.map compileOne) with
      | none => simp [found,next] at h
      | some tail =>
        have same : p :: tail = ps := by simpa [found,next] using h
        subst ps
        have first := compile_one_exact found
        have remain := ih next
        refine ⟨by simp [first.1,remain.1],?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | later
        · exact first.2
        · exact remain.2 q later

theorem compile_exact {g : Edges} {ps : Plan} (h : compile g = some ps) :
    ps.map Prod.fst = Components.split g ∧ ∀ p ∈ ps, Valid p := packed_exact h

theorem compile_none (p : CoverInput) : compile p.1 = none ↔ RookComponentPrice.minimum p = none := by
  rw [RookComponentPrice.minimum_none p 0]
  simp only [compile,pack_none,List.mem_map,compile_one_none _ p.2,RookComponentPrice.local_none _ 0]

def trim (cut forced : List Nat) : List Nat := cut.filter fun x => !forced.contains x

theorem trim_mem {cut forced : List Nat} {x : Nat} : x ∈ trim cut forced ↔ x ∈ cut ∧ x ∉ forced := by
  simp [trim]

theorem trim_clique {g : Edges} {cut : List Nat} (good : clique g cut = true) (forced : List Nat) :
    clique (Pivot.drop g forced) (trim cut forced) = true := by
  apply RookCliqueCut.clique_exact.mpr
  intro x hx y hy apart
  obtain ⟨inX,offX⟩ := trim_mem.mp hx
  obtain ⟨inY,offY⟩ := trim_mem.mp hy
  exact (RookCliqueCut.clique_exact.mp good x inX y inY apart).imp
    (fun h => Pivot.drop_iff.mpr ⟨h,offX,offY⟩) (fun h => Pivot.drop_iff.mpr ⟨h,offY,offX⟩)

theorem trim_drop (g : Edges) (cut forced : List Nat) :
    Pivot.drop (Pivot.drop g forced) (trim cut forced) = Pivot.drop (Pivot.drop g cut) forced := by
  unfold Pivot.drop
  simp only [List.filter_filter]
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp [Bool.eq_false_iff,trim_mem]
  tauto

def componentPrice (p : ComponentPlan) (weights : Edges) (forced : List Nat) : Nat :=
  RookComponentPrice.replay (Pivot.drop p.1 forced,weights) (trim p.2.1 forced) (clip p.2.2 forced)

theorem component_price_exact {p : ComponentPlan} (good : Valid p) (weights : Edges)
    (forced : List Nat) (budget : Nat) :
    componentPrice p weights forced ≤ budget ↔ weightedWithin ((Pivot.drop p.1 forced,weights),budget) := by
  have held := RookCliqueCut.clip_fits good.2 forced
  rw [← trim_drop] at held
  exact RookComponentPrice.replay_exact (trim_clique good.1 forced) held budget

private theorem exact_of_budget {p : CoverInput} {n : Nat}
    (bound : ∀ budget, n ≤ budget ↔ weightedWithin (p,budget)) : Exact p n := by
  have lower (s : Finset Nat) (hit : edgeCover p.1 s) : n ≤ score p.2 s :=
    (bound _).mpr ⟨s,hit,Nat.le_refl _⟩
  obtain ⟨s,covers,price⟩ := (bound n).mp (Nat.le_refl _)
  let t := s ∩ (vertices p.1).toFinset
  have covers' : edgeCover p.1 t := by
    intro e he
    exact (covers e he).imp
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
  have le : score p.2 t ≤ score p.2 s := Finset.sum_le_sum_of_subset Finset.inter_subset_left
  exact ⟨⟨t,Finset.inter_subset_right,covers',Nat.le_antisymm (le.trans price) (lower _ covers')⟩,lower⟩

def replay (ps : Plan) (weights : Edges) (forced : List Nat) : Nat :=
  (ps.map fun p => componentPrice p weights forced).sum

private theorem sum_exact {ps : Plan}
    (apart : ps.Pairwise fun p q => Disjoint (vertices p.1).toFinset (vertices q.1).toFinset)
    (ok : ∀ p ∈ ps, Valid p) (weights : Edges) (forced : List Nat) :
    Exact (((ps.map fun p => Pivot.drop p.1 forced).flatten),weights) (replay ps weights forced) := by
  induction ps with
  | nil =>
    exact ⟨⟨∅,Finset.empty_subset _,by simp [edgeCover],by simp [score,replay]⟩,fun _ _ => Nat.zero_le _⟩
  | cons p ps ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp apart
    have dis : Disjoint (vertices (Pivot.drop p.1 forced)).toFinset
        (vertices ((ps.map fun q => Pivot.drop q.1 forced).flatten)).toFinset := by
      refine Finset.disjoint_left.mpr fun v here later => ?_
      obtain ⟨e,he,whereIn⟩ := vertices_iff.mp (List.mem_toFinset.mp later)
      obtain ⟨h,hh,onEdge⟩ := List.mem_flatten.mp he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
      have inFirst := Pivot.vertices_mono (fun _ e => (Pivot.drop_iff.mp e).1) (List.mem_toFinset.mp here)
      have inRest := vertices_iff.mpr ⟨e,(Pivot.drop_iff.mp onEdge).1,whereIn⟩
      exact Finset.disjoint_left.mp (front q hq) (List.mem_toFinset.mpr inFirst) (List.mem_toFinset.mpr inRest)
    exact RookComponentPrice.append_optimum dis
      (exact_of_budget (component_price_exact (ok p (List.mem_cons_self ..)) weights forced))
      (ih tail (fun q hq => ok q (List.mem_cons_of_mem _ hq)))

theorem replay_exact {g : Edges} {ps : Plan} (built : compile g = some ps) (weights : Edges)
    (forced : List Nat) (budget : Nat) :
    replay ps weights forced ≤ budget ↔ weightedWithin ((Pivot.drop g forced,weights),budget) := by
  obtain ⟨same,ok⟩ := compile_exact built
  have apart : ps.Pairwise (fun p q => Disjoint (vertices p.1).toFinset (vertices q.1).toFinset) := by
    have mapped : (ps.map Prod.fst).Pairwise (fun a b : Edges => Disjoint (vertices a).toFinset (vertices b).toFinset) :=
      same.symm ▸ Components.split_disjoint g
    exact (List.pairwise_map (f := (Prod.fst : ComponentPlan → Edges))
      (R := fun a b : Edges => Disjoint (vertices a).toFinset (vertices b).toFinset)).mp mapped
  have edges (e : Nat × Nat) :
      e ∈ (ps.map (fun p => Pivot.drop p.1 forced)).flatten ↔ e ∈ Pivot.drop g forced := by
    constructor
    · intro h
      obtain ⟨part,there,hit⟩ := List.mem_flatten.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp there
      obtain ⟨he,first,second⟩ := Pivot.drop_iff.mp hit
      have block : p.1 ∈ Components.split g := same ▸ List.mem_map_of_mem hp
      exact Pivot.drop_iff.mpr ⟨(Components.split_edges g e).mp (List.mem_flatten.mpr ⟨_,block,he⟩),first,second⟩
    · intro hit
      obtain ⟨he,first,second⟩ := Pivot.drop_iff.mp hit
      obtain ⟨part,hp,mem⟩ := List.mem_flatten.mp ((Components.split_edges g e).mpr he)
      rw [← same] at hp
      obtain ⟨p,inPlan,rfl⟩ := List.mem_map.mp hp
      exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem inPlan,Pivot.drop_iff.mpr ⟨mem,first,second⟩⟩
  have costs := (sum_exact apart ok weights forced).within budget
  simpa only [weightedWithin,edgeCover,edges] using costs

def branchPrice (p : CoverInput) (cut : List Nat) (ps : Plan) (omitted : Option Nat) : Nat :=
  if loopFree p.1 omitted then
    let forced := outside p.1 cut omitted
    listScore p.2 (paid cut forced omitted) + replay ps p.2 forced
  else fullPrice p

theorem branch_exact {p : CoverInput} {cut : List Nat} {ps : Plan} {omitted : Option Nat}
    (built : compile (Pivot.drop p.1 cut) = some ps) (legal : loopFree p.1 omitted = true) (budget : Nat) :
    branchPrice p cut ps omitted ≤ budget ↔
      ∃ s : Finset Nat, edgeCover p.1 s ∧ score p.2 s ≤ budget ∧
        (paid cut (outside p.1 cut omitted) omitted).toFinset ⊆ s := by
  let forced := outside p.1 cut omitted
  let fixed := listScore p.2 (paid cut forced omitted)
  have rhs := RookCliqueCut.paid_split (q := (p,budget)) (xs := paid cut forced omitted) (List.nodup_dedup _)
  change _ ↔ fixed ≤ budget ∧ weightedWithin ((Pivot.drop p.1 (paid cut forced omitted),p.2),budget-fixed) at rhs
  rw [← RookCliqueCut.branch_edges legal,← replay_exact built p.2 forced (budget-fixed)] at rhs
  rw [rhs]
  change (if loopFree p.1 omitted then fixed + replay ps p.2 forced else fullPrice p) ≤ budget ↔ _
  simp only [legal,ite_true]
  omega

def atCut (p : CoverInput) (cut : List Nat) (ps : Plan) : Nat :=
  minFold ((choices cut).map (branchPrice p cut ps)) (fullPrice p)

private theorem full_affords (p : CoverInput) {budget : Nat} (h : fullPrice p ≤ budget) : weightedWithin (p,budget) := by
  refine ⟨(vertices p.1).toFinset,fun e he => .inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)),?_⟩
  have distinct : (vertices p.1).Nodup := List.nodup_dedup _
  change score p.2 (vertices p.1).toFinset ≤ budget
  rwa [← CoverPlateau.listScore_eq _ distinct]

theorem at_cut_exact {p : CoverInput} {cut : List Nat} {ps : Plan} (ok : clique p.1 cut = true)
    (built : compile (Pivot.drop p.1 cut) = some ps) (budget : Nat) :
    atCut p cut ps ≤ budget ↔ weightedWithin (p,budget) := by
  obtain ⟨there,lowest⟩ := minFold_spec ((choices cut).map (branchPrice p cut ps)) (fullPrice p)
  constructor
  · intro h
    rcases List.mem_cons.mp there with full | branch
    · exact full_affords p (full.symm ▸ h)
    · obtain ⟨omitted,_,value⟩ := List.mem_map.mp branch
      have enough : branchPrice p cut ps omitted ≤ budget := value.symm ▸ h
      by_cases legal : loopFree p.1 omitted = true
      · obtain ⟨s,hit,price,_⟩ := (branch_exact built legal budget).mp enough
        exact ⟨s,hit,price⟩
      · exact full_affords p (by simpa [branchPrice,legal] using enough)
  · rintro ⟨s,hit,price⟩
    obtain ⟨omitted,listed,legal,selected⟩ := RookCliqueCut.paid_for_cover ok hit
    have enough := (branch_exact built legal budget).mpr ⟨s,hit,price,selected⟩
    exact (lowest _ (List.mem_cons_of_mem _ (List.mem_map_of_mem listed))).trans enough

def quote (p : CoverInput) (cut : List Nat) : Option Nat :=
  if clique p.1 cut then (compile (Pivot.drop p.1 cut)).map (atCut p cut) else none

theorem quote_exact {p : CoverInput} {cut : List Nat} {n : Nat} (h : quote p cut = some n) (budget : Nat) :
    n ≤ budget ↔ weightedWithin (p,budget) := by
  by_cases ok : clique p.1 cut = true
  · cases result : compile (Pivot.drop p.1 cut) with
    | none => simp [quote,ok,result] at h
    | some ps =>
      have eq : atCut p cut ps = n := by simpa [quote,ok,result] using h
      exact eq ▸ at_cut_exact ok result budget
  · simp [quote,ok] at h

def minimum (p : CoverInput) : Option Nat := (cuts p.1).findSome? (quote p)

theorem minimum_exact {p : CoverInput} {n : Nat} (h : minimum p = some n) (budget : Nat) :
    n ≤ budget ↔ weightedWithin (p,budget) := by
  obtain ⟨_,_,chosen⟩ := List.exists_of_findSome?_eq_some h
  exact quote_exact chosen budget

theorem minimum_none (p : CoverInput) : minimum p = none ↔
    ∀ cut ∈ cuts p.1, clique p.1 cut = true → RookComponentPrice.minimum (Pivot.drop p.1 cut,p.2) = none := by
  rw [minimum,List.findSome?_eq_none_iff]
  apply forall_congr'
  intro cut
  apply imp_congr_right
  intro _
  by_cases ok : clique p.1 cut = true
  · simp [quote,ok,compile_none (Pivot.drop p.1 cut,p.2)]
  · simp [quote,ok]

def solve (q : WeightedQuery) : Option Bool := (minimum q.1).map (fun n => decide (n ≤ q.2))

theorem solve_exact {q : WeightedQuery} {b : Bool} (answer : solve q = some b) :
    b = true ↔ weightedWithin q := by
  rcases q with ⟨p,budget⟩
  cases result : minimum p with
  | none => simp [solve,result] at answer
  | some n =>
    have eq : decide (n ≤ budget) = b := by simpa [solve,result] using answer
    simp only [← eq,decide_eq_true_eq]
    exact minimum_exact result budget

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookNestedCut
