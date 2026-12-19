import ResidualProbeSharedSeedPairCoverSharedDemand

/-! Compile a checked separator plan into the local cost eliminator without enumerating cut masks. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand

open Cslib.Logic.PL Cslib.Complexity
open CoverEliminate (Within Table Network energy tableOf read edgeTable edgeFee)
open CoverSeparator (Plan Checked remaining admitted stateCost)
open CoverPlateau (listScore score)
open TwinQuotient (WeightedQuery readWeight weightedWithin)
open Leaves.Closure.Joint.Neighborhood.Crown (incident incident_iff)

def cutPrice (weights : Edges) (x : Nat) (picked : List Nat) : Nat :=
  if picked.contains (original x) then readWeight weights x else 0

def cutTable (weights : Edges) (x : Nat) : Table :=
  tableOf 1 [original x] (cutPrice weights x)

def taggedEdge (e : Nat × Nat) : Nat × Nat := (original e.1,original e.2)

def hardEdges (keys : List Requirement) (p : Plan) : Edges :=
  p.1.2.map taggedEdge ++ obligations keys

def costTables (cap : Nat) (q : WeightedQuery) (p : Plan) : Network :=
  let keys := requirements q.1.1 p
  (p.1.1.map (cutTable q.1.2)) ++
    ((hardEdges keys p).map (edgeTable q.2)) ++
    (p.2.map fun f => wiredTable cap (wire q.1.1 p.1.1 keys f) f.2)

theorem read_cutTable (weights : Edges) (x : Nat) (picked : List Nat) :
    read picked (cutTable weights x) = cutPrice weights x picked := by
  rw [cutTable,CoverEliminate.tableOf_read (by simp)]
  have same : (CoverEliminate.project [original x] picked).contains (original x) =
      picked.contains (original x) := by
    apply Bool.eq_iff_iff.mpr
    simp [CoverEliminate.project]
  simp only [cutPrice,same]

private theorem sum_cut (weights : Edges) (cut picked : List Nat) :
    (cut.map fun x => cutPrice weights x picked).sum = listScore weights (selected cut picked) := by
  induction cut with
  | nil => rfl
  | cons x rest prior =>
    cases h : picked.contains (original x) <;>
      simp only [cutPrice,selected,listScore,List.filter_cons,h,Bool.false_eq_true,
        ite_true,ite_false,List.map_cons,List.sum_cons,Nat.zero_add] at prior ⊢ <;> omega

theorem cached_width {cap : Nat} {q : WeightedQuery} {region : List Nat} {fs : CoverAdditive.Factors}
    (compiled : CoverAdditive.compile cap q region = some fs) :
    ∀ f ∈ fs, f.1.length ≤ cap := by
  simp only [CoverAdditive.compile] at compiled
  split at compiled <;> rename_i scan
  · rw [← Option.some.inj compiled]
    intro f present
    obtain ⟨xs,there,rfl⟩ := List.mem_map.mp present
    exact of_decide_eq_true (List.all_eq_true.mp scan xs there)
  · contradiction

theorem tables_energy {cap : Nat} {q : WeightedQuery} {p : Plan} (valid : ∀ f ∈ p.2, f.1.length ≤ cap)
    (picked : List Nat) :
    energy (costTables cap q p) picked =
      listScore q.1.2 (selected p.1.1 picked) +
        ((hardEdges (requirements q.1.1 p) p).map fun e => edgeFee q.2 e picked).sum +
        (p.2.map fun f => flagPrice q.1.1 p f picked).sum := by
  have component : (p.2.map (fun f =>
      read picked (wiredTable cap (wire q.1.1 p.1.1 (requirements q.1.1 p) f) f.2))) =
      p.2.map (fun f => flagPrice q.1.1 p f picked) := by
    apply List.map_congr_left
    intro f used
    rw [wiredTable_agrees,read_factorTable (valid f used)]
  simp only [energy,costTables,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    read_cutTable,CoverEliminate.read_edge,sum_cut,component]

private theorem edgeFee_iff {limit : Nat} {e : Nat × Nat} {picked : List Nat} :
    edgeFee limit e picked = 0 ↔ e.1 ∈ picked ∨ e.2 ∈ picked := by
  by_cases left : e.1 ∈ picked <;> by_cases right : e.2 ∈ picked <;> simp [edgeFee,left,right]

private theorem fee_zero {limit : Nat} {g : Edges} {picked : List Nat}
    (cover : edgeCover g picked.toFinset) : (g.map fun e => edgeFee limit e picked).sum = 0 := by
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro fee used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  exact edgeFee_iff.mpr ((cover e he).imp List.mem_toFinset.mp List.mem_toFinset.mp)

private theorem covers_from_fee {limit : Nat} {g : Edges} {picked : List Nat}
    (small : (g.map fun e => edgeFee limit e picked).sum ≤ limit) : edgeCover g picked.toFinset := by
  intro e he
  have entry : edgeFee limit e picked ∈ (g.map fun pair => edgeFee limit pair picked) :=
    List.mem_map_of_mem he
  have nonnegative {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
    induction xs with
    | nil => simp at h
    | cons a rest ih =>
      rcases List.mem_cons.mp h with rfl | inRest
      · simp
      · have lower := ih inRest
        simp only [List.sum_cons]
        omega
  have step := (nonnegative entry).trans small
  have zero : edgeFee limit e picked = 0 := by
    by_cases hit : (picked.contains e.1 || picked.contains e.2) = true <;>
      simp only [edgeFee,hit,Bool.false_eq_true,ite_true,ite_false] at step ⊢ <;> omega
  exact (edgeFee_iff.mp zero).imp List.mem_toFinset.mpr List.mem_toFinset.mpr

theorem retained_cut {g : Edges} {cut : List Nat} {e : Nat × Nat}
    (kept : e ∈ CoverSeparator.retained g (vertices g) cut) : e.1 ∈ cut ∧ e.2 ∈ cut := by
  obtain ⟨incidentEdge,left,right⟩ := Pivot.drop_iff.mp kept
  have fromGraph := (incident_iff.mp incidentEdge).1
  have exLeft : e.1 ∈ vertices g := vertices_iff.mpr ⟨e,fromGraph,.inl rfl⟩
  have exRight : e.2 ∈ vertices g := vertices_iff.mpr ⟨e,fromGraph,.inr rfl⟩
  constructor
  · by_contra missing
    exact left (List.mem_filter.mpr ⟨exLeft,by simp [missing]⟩)
  · by_contra missing
    exact right (List.mem_filter.mpr ⟨exRight,by simp [missing]⟩)

private theorem admitted_from_hard {cap width : Nat} {q : WeightedQuery} {p : Plan}
    (plan : Checked q (vertices q.1.1) width cap p) {picked : List Nat}
    (hard : edgeCover (hardEdges (requirements q.1.1 p) p) picked.toFinset) :
    admitted p [] (selected p.1.1 picked) = true := by
  apply Pendant.hits_exact.mpr
  intro e he
  have lies := retained_cut (plan.retainedOK ▸ he)
  have check := hard _ (List.mem_append_left _ (List.mem_map_of_mem (f := taggedEdge) he))
  exact check.imp
    (fun on => List.mem_toFinset.mpr (List.mem_filter.mpr ⟨lies.1,List.contains_iff_mem.mpr (List.mem_toFinset.mp on)⟩))
    (fun on => List.mem_toFinset.mpr (List.mem_filter.mpr ⟨lies.2,List.contains_iff_mem.mpr (List.mem_toFinset.mp on)⟩))

private theorem hard_extend {g : Edges} {p : Plan} {chosen : List Nat}
    (legal : admitted p [] chosen = true) :
    edgeCover (hardEdges (requirements g p) p) (extend (requirements g p) chosen).toFinset := by
  intro e he
  rcases List.mem_append.mp he with retained | forced
  · obtain ⟨old,present,rfl⟩ := List.mem_map.mp retained
    exact ((Pendant.hits_exact.mp legal) old present).imp
      (fun x => List.mem_toFinset.mpr ((mem_extend_original _ _ old.1).mpr (List.mem_toFinset.mp x)))
      (fun x => List.mem_toFinset.mpr ((mem_extend_original _ _ old.2).mpr (List.mem_toFinset.mp x)))
  · exact obligations_extend _ _ e forced

def PlanWithin (q : WeightedQuery) (p : Plan) : Prop :=
  ∃ chosen, chosen.Sublist p.1.1 ∧ admitted p [] chosen = true ∧ stateCost q p [] chosen ≤ q.2

theorem tables_exact {cap width : Nat} {q : WeightedQuery} {p : Plan}
    (plan : Checked q (vertices q.1.1) width cap p) :
    Within q.2 (costTables cap q p) ↔ PlanWithin q p := by
  have small := cached_width plan.cached
  constructor
  · rintro ⟨picked,budget⟩
    rw [tables_energy small] at budget
    have fees : ((hardEdges (requirements q.1.1 p) p).map fun e => edgeFee q.2 e picked).sum ≤ q.2 := by
      omega
    have hard := covers_from_fee fees
    have must : edgeCover (obligations (requirements q.1.1 p)) picked.toFinset :=
      fun e he => hard e (List.mem_append_right _ he)
    have prices : CoverAdditive.replay q.1.1 (selected p.1.1 picked) p.2 ≤
        (p.2.map fun f => flagPrice q.1.1 p f picked).sum :=
      List.sum_le_sum (fun f hf => flagPrice_lower hf must)
    refine ⟨selected p.1.1 picked,List.filter_sublist,admitted_from_hard plan hard,?_⟩
    change listScore q.1.2 (selected p.1.1 picked) + CoverAdditive.replay q.1.1 (selected p.1.1 picked) p.2 ≤ q.2
    omega
  · rintro ⟨chosen,sub,okay,paid⟩
    let picked := extend (requirements q.1.1 p) chosen
    refine ⟨picked,?_⟩
    rw [tables_energy small,fee_zero (hard_extend okay),Nat.add_zero,selected_extend plan.unique sub]
    have costs : (p.2.map (fun f => flagPrice q.1.1 p f picked)) =
        (p.2.map (CoverAdditive.factorCost q.1.1 chosen)) := by
      apply List.map_congr_left
      intro f hf
      exact flagPrice_extend hf sub.subset
    rw [costs]
    exact paid

theorem plan_exact {cap width : Nat} {q : WeightedQuery} {p : Plan}
    (plan : Checked q (vertices q.1.1) width cap p) :
    PlanWithin q p ↔ weightedWithin q := by
  let region := vertices q.1.1
  have outside : Disjoint ([] : List Nat).toFinset region.toFinset := by simp
  constructor
  · rintro ⟨chosen,sub,okay,paid⟩
    obtain ⟨s,cover,cost⟩ := CoverSeparator.admitted_witness plan outside sub okay
    refine ⟨s,?_,?_⟩
    · intro e he
      exact cover.2.2 e (CoverPlateau.mem_inner.mpr ⟨he,
        vertices_iff.mpr ⟨e,he,.inl rfl⟩,vertices_iff.mpr ⟨e,he,.inr rfl⟩⟩)
    · change score q.1.2 s ≤ q.2
      rw [cost]
      exact paid
  · rintro ⟨raw,cover,budget⟩
    classical
    let s := raw ∩ region.toFinset
    let chosen := p.1.1.filter fun x => decide (x ∈ s)
    have inside : s ⊆ region.toFinset := Finset.inter_subset_right
    have full : edgeCover (incident q.1.1 region) (([] : List Nat).toFinset ∪ s) := by
      intro e he
      have fromGraph := (incident_iff.mp he).1
      exact (cover e fromGraph).imp
        (fun on => Finset.mem_union.mpr (.inr (Finset.mem_inter.mpr ⟨on,
          List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,fromGraph,.inl rfl⟩)⟩)))
        (fun on => Finset.mem_union.mpr (.inr (Finset.mem_inter.mpr ⟨on,
          List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,fromGraph,.inr rfl⟩)⟩)))
    have parts := CoverSeparator.split_separator (cut := p.1.1) outside
      ((CoverSeparator.region_cover inside outside).mp full)
    have same : chosen.toFinset = s ∩ p.1.1.toFinset := by ext x; simp [chosen,and_comm]
    have small : score q.1.2 s ≤ q.2 := (Finset.sum_le_sum_of_subset (Finset.inter_subset_left :
      s ⊆ raw)).trans budget
    have sub : chosen.Sublist p.1.1 := List.filter_sublist
    refine ⟨chosen,sub,?_,?_⟩
    · apply Pendant.hits_exact.mpr
      rw [plan.retainedOK,List.toFinset_append,same]
      exact parts.1
    · have minCost := CoverAdditive.replay_exact (outside := ([] : List Nat) ++ chosen) plan.cached
      rw [List.toFinset_append,same] at minCost
      have low := minCost.lower _ parts.2
      unfold stateCost
      rw [CoverPlateau.listScore_eq _ (sub.nodup plan.unique),same]
      rw [CoverSeparator.separator_score q.1.2 (cut := p.1.1) inside] at small
      exact (Nat.add_le_add_left low _).trans small

def fullCut (cap : Nat) (g : Edges) : List Nat :=
  (SeparatorWitness.Packing.collect (vertices g).length cap g (vertices g)).flatten

theorem fullCut_passes (cap : Nat) (g : Edges) :
    CoverSeparator.screen cap g (vertices g) (fullCut cap g) = true := by
  cases passed : CoverSeparator.screen cap g (vertices g) (fullCut cap g) with
  | true => rfl
  | false =>
    have no : SeparatorWitness.Packing.greedyCut (vertices g).length cap g (vertices g) = none := by
      change (if CoverSeparator.screen cap g (vertices g) (fullCut cap g) then some (fullCut cap g) else none) = none
      rw [passed]
      rfl
    have needs := SeparatorWitness.Packing.greedyCut_vertex_lower no
    have len := (List.dedup_sublist (vertices g)).length_le
    have more : (vertices g).length+1 ≤ ((vertices g).length+1)*(cap+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((vertices g).length+1) (Nat.le_add_left 1 cap)
    omega

def build (cap : Nat) (q : WeightedQuery) : Option Plan :=
  CoverSeparator.cacheAt cap q (vertices q.1.1) (fullCut cap q.1.1)

theorem build_available (cap : Nat) (q : WeightedQuery) : (build cap q).isSome = true := by
  rw [build,CoverSeparator.cacheAt_screen,fullCut_passes]

theorem build_checked {cap : Nat} {q : WeightedQuery} {p : Plan} (found : build cap q = some p) :
    Checked q (vertices q.1.1) (vertices q.1.1).length cap p := by
  let region := vertices q.1.1
  let cut := (fullCut cap q.1.1).dedup
  have inside : cut ⊆ region :=
    fun _ h => (SeparatorWitness.Packing.collect_pack region.length cap q.1.1 region).inside (List.mem_dedup.mp h)
  let rest := CoverAdditive.compile cap q (remaining region cut)
  have staged : (rest.map fun factors => ((cut,CoverSeparator.retained q.1.1 region cut),factors)) = some p := found
  cases readied : rest with
  | none => simp only [readied,Option.map_none,reduceCtorEq] at staged
  | some fs =>
    have eq : ((cut,CoverSeparator.retained q.1.1 region cut),fs) = p := by
      rw [readied] at staged
      exact Option.some.inj staged
    rw [← eq]
    have unique : cut.Nodup := List.nodup_dedup _
    exact ⟨inside,unique,unique.length_le_of_subset inside,rfl,readied⟩

def run (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (build cap q).elim none fun p => CoverEliminate.decideWithin width q.2 (costTables cap q p)

theorem run_exact {cap width : Nat} {q : WeightedQuery} {answer : Bool}
    (found : run cap width q = some answer) : answer = true ↔ weightedWithin q := by
  cases h : build cap q with
  | none => simp [run,h] at found
  | some p =>
    have result : CoverEliminate.decideWithin width q.2 (costTables cap q p) = some answer :=
      by simpa only [run,h,Option.elim_some] using found
    have checked := build_checked h
    exact (CoverEliminate.decideWithin_exact result).trans ((tables_exact checked).trans (plan_exact checked))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand
