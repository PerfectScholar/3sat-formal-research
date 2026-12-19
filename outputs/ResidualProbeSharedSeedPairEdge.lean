import ResidualProbeSharedSeedPairEdgeEligibility

/-! One relaxed pair per connected component suffices when the resulting components are eligible. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Edge

open Cslib.Logic.PL Cslib.Complexity
open _root_.CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components
  (split split_edges split_disjoint sumCosts exact_append sum_costs_cons sum_costs_none)
open Pivot (Exact drop drop_iff)

def erasePair (es : Edges) (e : Nat × Nat) : Edges :=
  es.filter fun f => !(f == e || f == (e.2,e.1))

theorem erase_pair_iff {es : Edges} {e f : Nat × Nat} :
    f ∈ erasePair es e ↔ f ∈ es ∧ f ≠ e ∧ f ≠ (e.2,e.1) := by
  simp [erasePair]

theorem erase_cover {es : Edges} {e : Nat × Nat} (present : e ∈ es) (s : Finset Nat) :
    edgeCover es s ↔ edgeCover (erasePair es e) s ∧ (e.1 ∈ s ∨ e.2 ∈ s) := by
  constructor
  · exact fun all => ⟨fun f h => all f (erase_pair_iff.mp h).1,all e present⟩
  · rintro ⟨kept,endpoints⟩ f inEs
    by_cases same : f = e
    · exact same.symm ▸ endpoints
    by_cases reversed : f = (e.2,e.1)
    · rw [reversed]
      exact endpoints.symm
    exact kept _ (erase_pair_iff.mpr ⟨inEs,same,reversed⟩)

theorem endpoint_subset {es : Edges} {e : Nat × Nat} {u : Nat} (side : u = e.1 ∨ u = e.2) :
    drop es [u] ⊆ erasePair es e := by
  intro f hf
  obtain ⟨inEs,left,right⟩ := drop_iff.mp hf
  refine erase_pair_iff.mpr ⟨inEs,?_,?_⟩
  · intro same
    subst f
    rcases side with rfl | rfl
    · exact left (by simp)
    · exact right (by simp)
  · intro same
    subst f
    rcases side with rfl | rfl
    · exact right (by simp)
    · exact left (by simp)

theorem relaxation_gap {es : Edges} {e : Nat × Nat} {before after : Nat} (seen : e ∈ es)
    (relaxed : Exact (erasePair es e) before) (full : Exact es after) :
    before ≤ after ∧ after ≤ before + 1 ∧
      (after = before ↔ ∃ s : Finset Nat,edgeCover (erasePair es e) s ∧
        s.card = before ∧ (e.1 ∈ s ∨ e.2 ∈ s)) := by
  obtain ⟨s,_,covers,card⟩ := relaxed.1
  obtain ⟨t,_,hits,tcard⟩ := full.1
  have lower : before ≤ after := tcard ▸ relaxed.2 t ((erase_cover seen t).mp hits).1
  have fixed : edgeCover es (insert e.1 s) := (erase_cover seen _).mpr
    ⟨fun f hf => (covers f hf).imp (fun h => Finset.mem_insert_of_mem h) (fun h => Finset.mem_insert_of_mem h),
      Or.inl (Finset.mem_insert_self _ _)⟩
  have upper : after ≤ before + 1 := (full.2 _ fixed).trans (card ▸ Finset.card_insert_le _ _)
  refine ⟨lower,upper,?_,?_⟩
  · intro eq
    obtain ⟨part,endpoints⟩ := (erase_cover seen t).mp hits
    exact ⟨t,part,tcard.trans eq,endpoints⟩
  · rintro ⟨u,ready,size,endpoints⟩
    exact Nat.le_antisymm (size ▸ full.2 u ((erase_cover seen u).mpr ⟨ready,endpoints⟩)) lower

def endpointCost (es : Edges) (u : Nat) : Option Nat :=
  (Components.minimum (drop es [u])).map fun n => 1+n

def atEdge (es : Edges) (e : Nat × Nat) : Option Nat :=
  (endpointCost es e.1).bind fun left => (endpointCost es e.2).map fun right => min left right

def choice (es : Edges) : Option (Nat × Nat) :=
  es.find? fun e => check (erasePair es e)

theorem choice_some {es : Edges} {e : Nat × Nat} (chosen : choice es = some e) :
    e ∈ es ∧ eligible (erasePair es e) :=
  ⟨List.mem_of_find?_eq_some chosen,(check_exact _).mp
    (List.find?_some (p := fun f => check (erasePair es f)) chosen)⟩

theorem choice_none {es : Edges} : choice es = none ↔ ∀ e ∈ es,¬ eligible (erasePair es e) := by
  simp only [choice,List.find?_eq_none,← check_exact]

theorem at_edge_available {es : Edges} {e : Nat × Nat} (ready : eligible (erasePair es e)) :
    ∃ n,atEdge es e = some n := by
  obtain ⟨a,left⟩ := (minimum_available _).mpr (eligible_mono (endpoint_subset (Or.inl rfl)) ready)
  obtain ⟨b,right⟩ := (minimum_available _).mpr (eligible_mono (endpoint_subset (Or.inr rfl)) ready)
  exact ⟨min (1+a) (1+b),by simp [atEdge,endpointCost,left,right]⟩

theorem at_edge_exact {es : Edges} {e : Nat × Nat} {n : Nat} (seen : e ∈ es)
    (answer : atEdge es e = some n) : Exact es n := by
  have exactCost {u k : Nat} (hu : u ∈ vertices es) (cost : Components.minimum (drop es [u]) = some k) :
      (∃ s : Finset Nat,s ⊆ (vertices es).toFinset ∧ edgeCover es s ∧ s.card = 1+k) ∧
      ∀ s : Finset Nat,edgeCover es s → u ∈ s → 1+k ≤ s.card := by
    obtain ⟨⟨s,ok,_,all,size⟩,lower⟩ := Pivot.force_exact (force := [u])
      (by simp) (by simpa) (Components.minimum_exact cost)
    exact ⟨⟨s,ok,all,size⟩,fun a h includeU => lower a h (by simpa)⟩
  cases a : Components.minimum (drop es [e.1]) with
  | none => simp [atEdge,endpointCost,a] at answer
  | some l =>
    cases b : Components.minimum (drop es [e.2]) with
    | none => simp [atEdge,endpointCost,a,b] at answer
    | some r =>
      have eq : min (1+l) (1+r) = n := by simpa [atEdge,endpointCost,a,b] using answer
      obtain ⟨left,lowerL⟩ := exactCost (vertices_iff.mpr ⟨e,seen,.inl rfl⟩) a
      obtain ⟨right,lowerR⟩ := exactCost (vertices_iff.mpr ⟨e,seen,.inr rfl⟩) b
      refine eq ▸ ⟨?_,fun s hs => (hs e seen).elim ?_ ?_⟩
      · rcases Nat.le_total (1+l) (1+r) with le | le
        · simpa only [Nat.min_eq_left le] using left
        · simpa only [Nat.min_eq_right le] using right
      · exact fun u => (min_le_left ..).trans (lowerL s hs u)
      · exact fun v => (min_le_right ..).trans (lowerR s hs v)

def localMinimum (es : Edges) : Option Nat :=
  (Pivot.localMinimum es).orElse fun _ => (choice es).bind (atEdge es)

theorem local_exact {es : Edges} {n : Nat} (answer : localMinimum es = some n) : Exact es n := by
  cases base : Pivot.localMinimum es with
  | some k =>
    have eq : k = n := by simpa [localMinimum,base] using answer
    exact eq ▸ Pivot.local_minimum_exact base
  | none =>
    cases chosen : choice es with
    | none => simp [localMinimum,base,chosen] at answer
    | some e => exact at_edge_exact (choice_some chosen).1 (by simpa [localMinimum,base,chosen] using answer)

theorem local_none (es : Edges) : localMinimum es = none ↔
    Pivot.localMinimum es = none ∧ ∀ e ∈ es,¬ eligible (erasePair es e) := by
  rw [← choice_none]
  cases base : Pivot.localMinimum es with
  | some k => simp [localMinimum,base]
  | none =>
    cases chosen : choice es with
    | none => simp [localMinimum,base,chosen]
    | some e =>
      obtain ⟨n,value⟩ := at_edge_available (choice_some chosen).2
      simp [localMinimum,base,chosen,value]

private theorem sum_exact {parts : List Edges} {n : Nat}
    (separate : parts.Pairwise fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset)
    (answer : sumCosts (parts.map localMinimum) = some n) : Exact parts.flatten n := by
  induction parts generalizing n with
  | nil =>
    have zero : 0 = n := by simpa [sumCosts] using answer
    subst n
    exact ⟨⟨∅,Finset.empty_subset _,by simp [edgeCover],rfl⟩,fun _ _ => Nat.zero_le _⟩
  | cons part tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp separate
    have apart : Disjoint (vertices part).toFinset (vertices tail.flatten).toFinset := by
      refine Finset.disjoint_left.mpr fun v first later => ?_
      obtain ⟨e,he,eq⟩ := vertices_iff.mp (List.mem_toFinset.mp later)
      obtain ⟨b,mem,edge⟩ := List.mem_flatten.mp he
      exact Finset.disjoint_left.mp (head b mem) first (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,edge,eq⟩))
    rw [List.map_cons,sum_costs_cons] at answer
    cases a : localMinimum part with
    | none => simp [a] at answer
    | some m =>
      cases b : sumCosts (tail.map localMinimum) with
      | none => simp [a,b] at answer
      | some k =>
        have eq : m+k = n := by simpa [a,b] using answer
        exact eq ▸ exact_append apart (local_exact a) (ih rest b)

def minimum (es : Edges) : Option Nat := sumCosts ((split es).map localMinimum)

theorem minimum_exact {es : Edges} {n : Nat} (answer : minimum es = some n) : Exact es n := by
  obtain ⟨⟨s,within,cover,count⟩,lower⟩ := sum_exact (split_disjoint es) answer
  have same (t : Finset Nat) : edgeCover (split es).flatten t ↔ edgeCover es t := by simp only [edgeCover,split_edges]
  exact ⟨⟨s,(fun _ hx => List.mem_toFinset.mpr
    (Pivot.vertices_mono (fun e he => (split_edges es e).mp he) (List.mem_toFinset.mp (within hx)))),
    (same _).mp cover,count⟩,fun t hit => lower t ((same _).mpr hit)⟩

theorem minimum_none (es : Edges) : minimum es = none ↔
    ∃ part ∈ split es,Pivot.localMinimum part = none ∧ ∀ e ∈ part,¬ eligible (erasePair part e) := by
  simp [minimum,sum_costs_none,List.mem_map,local_none]

def cost (q : Input) : Option (Option Nat) :=
  let rows := normalized q
  let forced := singles rows
  let live := residual rows forced
  if rows.any List.isEmpty then some none else
    if pairOnly live then (minimum (edges live)).map (fun k => some (forced.length+k)) else none

theorem cost_optimum {q : Input} {n : Nat} (answer : cost q = some (some n)) : optimum q n := by
  unfold cost at answer
  dsimp only at answer
  split at answer
  · simp at answer
  · split at answer
    · rename_i shape
      cases h : minimum (edges (residual (normalized q) (singles (normalized q)))) with
      | none => simp [h] at answer
      | some k =>
        have eq : (singles (normalized q)).length+k = n := by simpa [h] using answer
        exact eq ▸ Components.optimum_of_exact shape (minimum_exact h)
    · contradiction

def within (q : Input × Nat) : Option Bool :=
  (cost q.1).map (fun n => n.elim false (fun k => decide (k ≤ q.2)))

theorem within_exact (q : Input × Nat) {b : Bool} (answer : within q = some b) :
    b = true ↔ grouped q.1.1 q.1.2 q.2 ∈ SmallRefutation := by
  unfold within at answer
  cases h : cost q.1 with
  | none => simp [h] at answer
  | some state =>
    cases state with
    | some n =>
      simp only [h,Option.map_some,Option.elim_some,Option.some.injEq] at answer
      rw [← answer,decide_eq_true_eq,optimum_grouped (cost_optimum h)]
    | none =>
      have empty : (normalized q.1).any List.isEmpty = true := by
        unfold cost at h
        dsimp only at h
        split at h
        · assumption
        · split at h
          · cases c : minimum (edges (residual (normalized q.1) (singles (normalized q.1)))) <;> simp [c] at h
          · contradiction
      exact Components.within_exact q
        (by simpa [h,Components.within,Components.cost,empty] using answer)

def attempt (q : Instance × Input) : Option Bool :=
  if q.1 == grouped q.2.1 q.2.2 q.1.2.2 then within (q.2,q.1.2.2) else none

theorem attempt_exact (q : Instance × Input) {b : Bool} (answer : attempt q = some b) :
    b = true ↔ q.1 ∈ SmallRefutation := by
  unfold attempt at answer
  split at answer
  · rename_i eq
    exact (within_exact _ answer).trans
      (Iff.of_eq (congrArg (fun x => x ∈ SmallRefutation) (beq_iff_eq.mp eq).symm))
  · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Edge
