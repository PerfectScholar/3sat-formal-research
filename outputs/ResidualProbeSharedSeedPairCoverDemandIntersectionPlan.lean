import ResidualProbeSharedSeedPairCoverDemandIntersection

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection

open Cslib.Logic.PL Cslib.Complexity
open CoverSeparator (Plan Checked)
open TwinQuotient (WeightedQuery weightedWithin)
open CoverEliminate (Within Table Network energy tableOf read edgeTable edgeFee project)

def clauseFee (limit : Nat) (okay : Bool) : Nat := if okay then 0 else limit+1

def implyFee (limit : Nat) (e : Nat × Nat) (picked : List Nat) : Nat :=
  clauseFee limit (!picked.contains e.1 || picked.contains e.2)

def implyTable (limit : Nat) (e : Nat × Nat) : Table :=
  tableOf 2 [e.1,e.2].dedup (implyFee limit e)

theorem read_imply (limit : Nat) (e : Nat × Nat) (picked : List Nat) :
    read picked (implyTable limit e) = implyFee limit e picked := by
  have width : [e.1,e.2].dedup.length ≤ 2 := (List.dedup_sublist _).length_le.trans (by simp)
  rw [implyTable,CoverEliminate.tableOf_read width]
  have same (x : Nat) (hx : x ∈ [e.1,e.2]) :
      (project [e.1,e.2].dedup picked).contains x = picked.contains x := by
    apply Bool.eq_iff_iff.mpr
    simp [project,hx]
  simp only [implyFee,same e.1 List.mem_cons_self,same e.2 (by simp)]

private theorem sum_fee {A : Type} (limit : Nat) (xs : List A) (passes : A → Bool) :
    (xs.map fun x => clauseFee limit (passes x)).sum ≤ limit ↔ ∀ x ∈ xs, passes x = true := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    cases ok : passes x
    · simp only [List.map_cons,List.sum_cons,clauseFee,ok,Bool.false_eq_true,ite_false]
      constructor
      · intro tooBig
        omega
      · intro all
        exact False.elim (by simpa only [ok,Bool.false_eq_true] using all x List.mem_cons_self)
    · have fee : clauseFee limit (passes x) = 0 := by simp [clauseFee,ok]
      simp only [List.map_cons,List.sum_cons,fee,Nat.zero_add,ih]
      exact ⟨fun all x' hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ ok) (fun h => all x' h),
        fun all x' hx => all x' (List.mem_cons_of_mem _ hx)⟩

private theorem edge_test (limit : Nat) (es : Edges) (picked : List Nat) :
    (es.map fun e => edgeFee limit e picked).sum ≤ limit ↔ edgeCover es picked.toFinset := by
  rw [show (es.map fun e => edgeFee limit e picked) =
    (es.map fun e => clauseFee limit (picked.contains e.1 || picked.contains e.2)) from rfl,sum_fee]
  simp [edgeCover,Bool.or_eq_true]

private theorem imply_test (limit : Nat) (es : Edges) (picked : List Nat) :
    (es.map fun e => implyFee limit e picked).sum ≤ limit ↔ Fires es picked := by
  simp only [implyFee,sum_fee,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem,
    Fires]
  constructor
  · intro all e he hx
    exact (all e he).resolve_left (fun off => off (List.contains_iff_mem.mpr hx))
  · intro all e he
    by_cases hx : e.1 ∈ picked
    · exact .inr (all e he hx)
    · exact .inl (fun on => hx (List.contains_iff_mem.mp on))

private theorem edge_zero (limit : Nat) (es : Edges) (picked : List Nat)
    (good : edgeCover es picked.toFinset) : (es.map fun e => edgeFee limit e picked).sum = 0 := by
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro n hn
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
  have hit : picked.contains e.1 = true ∨ picked.contains e.2 = true :=
    (good e he).imp (fun x => List.contains_iff_mem.mpr (List.mem_toFinset.mp x))
      (fun x => List.contains_iff_mem.mpr (List.mem_toFinset.mp x))
  simp only [edgeFee,Bool.or_eq_true_iff.mpr hit,ite_true]

private theorem imply_zero (limit : Nat) (es : Edges) (picked : List Nat)
    (good : Fires es picked) : (es.map fun e => implyFee limit e picked).sum = 0 := by
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro n hn
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
  by_cases hx : e.1 ∈ picked
  · have yes : picked.contains e.2 = true := List.contains_iff_mem.mpr (good e he hx)
    simp only [implyFee,clauseFee,yes,Bool.or_true,ite_true]
  · simp [implyFee,clauseFee,hx]

def components (cap : Nat) (q : WeightedQuery) (p : Plan) : Network :=
  (p.2.map fun f => wiredTable cap (wire q.1.1 p.1.1 (requirements q.1.1 p) f) f.2)

def cuts (q : WeightedQuery) (p : Plan) : Network := p.1.1.map (cutTable q.1.2)

def coverPart (q : WeightedQuery) (p : Plan) (common : List Nat) : Edges :=
  p.1.2.map taggedEdge ++ coverEdges (requirements q.1.1 p) common

def withIntersection (cap : Nat) (q : WeightedQuery) (p : Plan) (common : List Nat) : Network :=
  cuts q p ++ components cap q p ++
    ((coverPart q p common).map (edgeTable q.2)) ++
    ((arrows (requirements q.1.1 p) common).map (implyTable q.2))

private theorem base_unchanged (cap : Nat) (q : WeightedQuery) (p : Plan) (common picked : List Nat) :
    energy (cuts q p) (extendBridge (requirements q.1.1 p) common picked) = energy (cuts q p) picked ∧
      energy (components cap q p) (extendBridge (requirements q.1.1 p) common picked) =
        energy (components cap q p) picked := by
  constructor <;> apply CoverEliminate.energy_congr <;> intro x hx
  · obtain ⟨t,ht,used⟩ := CoverEliminate.mem_names.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
    change x ∈ [original v] at used
    obtain rfl := List.mem_singleton.mp used
    exact extend_other (bridge_not_original _ _)
  · obtain ⟨t,ht,used⟩ := CoverEliminate.mem_names.mp hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
    rw [wiredTable_agrees] at used
    change x ∈ factorFlags q.1.1 p f at used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    exact extend_other (bridge_not_flag (requirement_mem hf hv))

private theorem retained_unchanged {q : WeightedQuery} {p : Plan} {common picked : List Nat}
    (old : edgeCover (p.1.2.map taggedEdge) picked.toFinset) :
    edgeCover (p.1.2.map taggedEdge) (extendBridge (requirements q.1.1 p) common picked).toFinset := by
  intro e he
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp he
  have on := old _ he
  exact on.imp
    (fun h => List.mem_toFinset.mpr ((extend_other (bridge_not_original _ raw.1)).mpr (List.mem_toFinset.mp h)))
    (fun h => List.mem_toFinset.mpr ((extend_other (bridge_not_original _ raw.2)).mpr (List.mem_toFinset.mp h)))

private theorem energy_split (cap : Nat) (q : WeightedQuery) (p : Plan) (s a : List Nat) :
    energy (withIntersection cap q p s) a =
      energy (cuts q p) a + energy (components cap q p) a +
        ((coverPart q p s).map fun e => edgeFee q.2 e a).sum +
        ((arrows (requirements q.1.1 p) s).map fun e => implyFee q.2 e a).sum := by
  simp only [withIntersection,energy,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    CoverEliminate.read_edge,read_imply]

private theorem energy_plain (cap : Nat) (q : WeightedQuery) (p : Plan) (a : List Nat) :
    energy (SharedDemand.costTables cap q p) a =
      energy (cuts q p) a + energy (components cap q p) a +
        ((hardEdges (requirements q.1.1 p) p).map fun e => edgeFee q.2 e a).sum := by
  simp only [SharedDemand.costTables,cuts,components,energy,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,CoverEliminate.read_edge]
  ac_rfl

theorem intersection_exact (cap : Nat) (q : WeightedQuery) (p : Plan) (s : List Nat) :
    Within q.2 (withIntersection cap q p s) ↔ Within q.2 (SharedDemand.costTables cap q p) := by
  let keys := requirements q.1.1 p
  constructor
  · rintro ⟨a,within⟩
    rw [energy_split] at within
    have linked : ((arrows keys s).map fun e => implyFee q.2 e a).sum ≤ q.2 := by
      change _ + _ + _ + ((arrows keys s).map fun e => implyFee q.2 e a).sum ≤ _ at within
      omega
    have hit : ((coverPart q p s).map fun e => edgeFee q.2 e a).sum ≤ q.2 := by omega
    have covered := (edge_test q.2 _ _).mp hit
    have obeyed : edgeCover (coverEdges keys s) a.toFinset := fun e he =>
      covered e (List.mem_append_right _ he)
    have original := expand_forces obeyed ((imply_test q.2 _ _).mp linked)
    have hard : edgeCover (hardEdges keys p) a.toFinset := by
      intro e he
      rcases List.mem_append.mp he with old | resumes
      · exact covered e (List.mem_append_left _ old)
      · exact original e resumes
    refine ⟨a,?_⟩
    rw [energy_plain,edge_zero _ _ _ hard]
    omega
  · rintro ⟨a,within⟩
    rw [energy_plain] at within
    have hit : ((hardEdges keys p).map fun e => edgeFee q.2 e a).sum ≤ q.2 := by
      change _ + _ + ((hardEdges keys p).map fun e => edgeFee q.2 e a).sum ≤ _ at within
      omega
    have hard := (edge_test q.2 _ _).mp hit
    have prev : edgeCover (obligations keys) a.toFinset := fun e he =>
      hard e (List.mem_append_right _ he)
    have retained : edgeCover (p.1.2.map taggedEdge) a.toFinset := fun e he =>
      hard e (List.mem_append_left _ he)
    let extended := extendBridge keys s a
    have ⟨covered,obeyed⟩ := obligations_extendBridge (common := s) prev
    have both : edgeCover (coverPart q p s) extended.toFinset := by
      intro e he
      rcases List.mem_append.mp he with old | incoming
      · exact retained_unchanged (q := q) (p := p) retained e old
      · exact covered e incoming
    have ⟨sameCut,sameParts⟩ := base_unchanged cap q p s a
    refine ⟨extended,?_⟩
    rw [energy_split,edge_zero _ _ _ both,imply_zero _ _ _ obeyed,Nat.add_zero]
    change energy (cuts q p) (extendBridge keys s a) + energy (components cap q p) (extendBridge keys s a) ≤ q.2
    rw [sameCut,sameParts]
    omega

def commonPorts (r s : Requirement) : List Nat := (r.2.filter s.2.contains).dedup

def candidates (keys : List Requirement) : List (List Nat) :=
  keys.flatMap fun r => keys.map (commonPorts r)

def profitable (keys : List Requirement) (s : List Nat) : Bool :=
  let k := participantCount keys s
  decide (s.length+k < s.length*k)

def choose (keys : List Requirement) : Option (List Nat) :=
  (candidates keys).find? (profitable keys)

theorem choose_saves {keys : List Requirement} {s : List Nat} (found : choose keys = some s)
    (unique : ∀ r ∈ keys, r.2.Nodup) :
    (coverEdges keys s).length + (arrows keys s).length < (obligations keys).length := by
  obtain ⟨r,_,actual⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp actual
  exact total_saves (List.nodup_dedup _) unique
    (of_decide_eq_true (List.find?_some (p := profitable keys) found))

theorem registered_distinct (g : Edges) (p : Plan) : ∀ r ∈ requirements g p, r.2.Nodup := by
  intro r hr
  obtain ⟨f,_,uses⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp uses
  simp only [requirement]
  split
  · exact List.nodup_nil
  · exact ((List.nodup_dedup _).filter _).filter _

def decidePlan (cap width : Nat) (q : WeightedQuery) (p : Plan) : Option Bool :=
  let base := fun _ : Unit => CoverEliminate.decideWithin width q.2 (SharedDemand.costTables cap q p)
  (choose (requirements q.1.1 p)).elim (base ()) fun s =>
    (CoverEliminate.decideWithin width q.2 (withIntersection cap q p s)).orElse base

theorem decidePlan_exact {cap width regionWidth : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (plan : Checked q (vertices q.1.1) regionWidth cap p)
    (h : decidePlan cap width q p = some b) : b = true ↔ weightedWithin q := by
  have plain (yes : CoverEliminate.decideWithin width q.2 (SharedDemand.costTables cap q p) = some b) :
      b = true ↔ weightedWithin q :=
    (CoverEliminate.decideWithin_exact yes).trans ((tables_exact plan).trans (plan_exact plan))
  cases search : choose (requirements q.1.1 p) with
  | none => exact plain (by simpa only [decidePlan,search,Option.elim_none] using h)
  | some s =>
    cases actual : CoverEliminate.decideWithin width q.2 (withIntersection cap q p s) with
    | none => exact plain (by simpa [decidePlan,search,actual] using h)
    | some result =>
      have yes : result = b := by simpa [decidePlan,search,actual] using h
      subst b
      exact (CoverEliminate.decideWithin_exact actual).trans
        ((intersection_exact cap q p s).trans ((tables_exact plan).trans (plan_exact plan)))

def run (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (SharedDemand.build cap q).elim none (decidePlan cap width q)

theorem run_exact {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (h : run cap width q = some b) : b = true ↔ weightedWithin q := by
  cases found : SharedDemand.build cap q with
  | none => simp [run,found] at h
  | some p =>
    exact decidePlan_exact (SharedDemand.build_checked found) (by simpa only [run,found,Option.elim_some] using h)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection
