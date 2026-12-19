import ResidualProbeSharedSeedPairPivot
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative

/-! Independently solve the components before combining their exact cover costs. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components

open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups)
open Pivot (Exact vertices_mono localMinimum local_minimum_exact)

open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup representative representative_exact)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk Arc)

def keys (table : Edges) : List Nat := (table.map Prod.snd).dedup

def block (es table : Edges) (key : Nat) : Edges :=
  es.filter fun e => lookup table e.1 == key

def splitWith (p : Edges × Edges) : List Edges := (keys p.2).map (block p.1 p.2)

def split (es : Edges) : List Edges := splitWith (es,aliases es)

theorem edge_labels {es : Edges} {e : Nat × Nat} (used : e ∈ es) :
    representative es e.1 = representative es e.2 :=
  (representative_exact ..).mpr (Relation.ReflTransGen.single (show Arc es e.1 e.2 from Or.inl used))

theorem block_iff {es : Edges} {key : Nat} {e : Nat × Nat} :
    e ∈ block es (aliases es) key ↔ e ∈ es ∧ representative es e.1 = key := by
  simp [block,representative]

theorem block_vertex {es : Edges} {key v : Nat} (used : v ∈ vertices (block es (aliases es) key)) :
    representative es v = key := by
  obtain ⟨e,he,eq⟩ := vertices_iff.mp used
  have fromKey := (block_iff.mp he).2
  rcases eq with rfl | rfl
  · exact fromKey
  · exact (edge_labels (block_iff.mp he).1).symm.trans fromKey

theorem block_connected {es : Edges} {key u v : Nat}
    (a : u ∈ vertices (block es (aliases es) key)) (b : v ∈ vertices (block es (aliases es) key)) :
    Walk es u v :=
  (representative_exact ..).mp ((block_vertex a).trans (block_vertex b).symm)

theorem split_edges (es : Edges) (e : Nat × Nat) : e ∈ (split es).flatten ↔ e ∈ es := by
  constructor
  · intro hit
    obtain ⟨part,there,used⟩ := List.mem_flatten.mp hit
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp there
    exact (block_iff.mp used).1
  · intro used
    let key := representative es e.1
    have existsVertex : e.1 ∈ vertices es := vertices_iff.mpr ⟨e,used,Or.inl rfl⟩
    have vertex : e.1 ∈
        ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch.vertices es :=
      existsVertex
    have labeled : (e.1,key) ∈ aliases es := by
      unfold aliases
      apply List.mem_map.mpr
      refine ⟨e.1,vertex,Prod.ext rfl ?_⟩
      exact (ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch.lookup_aliases ..).symm
    have named : key ∈ keys (aliases es) := List.mem_dedup.mpr (List.mem_map_of_mem (f := Prod.snd) labeled)
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem named,block_iff.mpr ⟨used,rfl⟩⟩

theorem split_disjoint (es : Edges) :
    (split es).Pairwise fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset := by
  unfold split splitWith
  apply List.pairwise_map.mpr
  apply (List.nodup_iff_pairwise_ne.mp (List.nodup_dedup _)).imp
  intro a b apart
  refine Finset.disjoint_left.mpr fun v first second => ?_
  exact apart ((block_vertex (List.mem_toFinset.mp first)).symm.trans (block_vertex (List.mem_toFinset.mp second)))

theorem exact_append {a b : Edges} {m n : Nat}
    (separate : Disjoint (vertices a).toFinset (vertices b).toFinset)
    (left : Exact a m) (right : Exact b n) : Exact (a ++ b) (m+n) := by
  obtain ⟨⟨s,inA,coverA,countA⟩,lowerA⟩ := left
  obtain ⟨⟨t,inB,coverB,countB⟩,lowerB⟩ := right
  have dis : Disjoint s t := separate.mono inA inB
  refine ⟨⟨s ∪ t,?_,?_,by rw [Finset.card_union_of_disjoint dis,countA,countB]⟩,?_⟩
  · apply Finset.union_subset
    · exact fun _ h => List.mem_toFinset.mpr
        (vertices_mono (fun _ => List.mem_append_left _) (List.mem_toFinset.mp (inA h)))
    · exact fun _ h => List.mem_toFinset.mpr
        (vertices_mono (fun _ => List.mem_append_right _) (List.mem_toFinset.mp (inB h)))
  · intro e seen
    rcases List.mem_append.mp seen with before | after
    · exact (coverA _ before).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · exact (coverB _ after).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  · intro chosen all
    let aNames := (vertices a).toFinset
    have aHit : edgeCover a (chosen ∩ aNames) := by
      intro e he
      exact (all _ (List.mem_append_left _ he)).imp
        (fun found => Finset.mem_inter.mpr ⟨found,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inl rfl⟩)⟩)
        (fun found => Finset.mem_inter.mpr ⟨found,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inr rfl⟩)⟩)
    have bHit : edgeCover b (chosen \ aNames) := by
      intro e he
      exact (all _ (List.mem_append_right _ he)).imp
        (fun found => Finset.mem_sdiff.mpr ⟨found,fun bad => Finset.disjoint_left.mp separate bad
          (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inl rfl⟩))⟩)
        (fun found => Finset.mem_sdiff.mpr ⟨found,fun bad => Finset.disjoint_left.mp separate bad
          (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inr rfl⟩))⟩)
    have eq := Finset.card_sdiff_add_card_inter chosen aNames
    have lower₁ := lowerA _ aHit
    have lower₂ := lowerB _ bHit
    omega

def sumCosts (xs : List (Option Nat)) : Option Nat :=
  if xs.any Option.isNone then none else some ((xs.map fun n => n.getD 0).sum)

theorem sum_costs_cons (head : Option Nat) (tail : List (Option Nat)) :
    sumCosts (head :: tail) = head.bind (fun m => (sumCosts tail).map fun n => m + n) := by
  cases head <;> cases h : tail.any Option.isNone <;> simp [sumCosts,h]

theorem sum_costs_none (xs : List (Option Nat)) : sumCosts xs = none ↔ none ∈ xs := by
  simp [sumCosts,List.any_eq_true,Option.isNone_iff_eq_none]

theorem split_cost {parts : List Edges} {n : Nat}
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
      refine Finset.disjoint_left.mpr fun v front later => ?_
      obtain ⟨e,he,eq⟩ := vertices_iff.mp (List.mem_toFinset.mp later)
      obtain ⟨b,mem,edge⟩ := List.mem_flatten.mp he
      exact Finset.disjoint_left.mp (head b mem) front (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,edge,eq⟩))
    rw [List.map_cons,sum_costs_cons] at answer
    cases a : localMinimum part with
    | none => simp [a] at answer
    | some m =>
      cases b : sumCosts (tail.map localMinimum) with
      | none => simp [a,b] at answer
      | some k =>
        have eq : m + k = n := by simpa [a,b] using answer
        exact eq ▸ exact_append apart (local_minimum_exact a) (ih rest b)

def minimum (es : Edges) : Option Nat := sumCosts ((split es).map localMinimum)

theorem minimum_exact {es : Edges} {n : Nat} (answer : minimum es = some n) : Exact es n := by
  obtain ⟨⟨s,within,cover,count⟩,lower⟩ := split_cost (split_disjoint es) answer
  have same : ∀ t,edgeCover (split es).flatten t ↔ edgeCover es t := fun t => by
    simp only [edgeCover,split_edges]
  exact ⟨⟨s,(fun _ hx => List.mem_toFinset.mpr
    (vertices_mono (fun e he => (split_edges es e).mp he) (List.mem_toFinset.mp (within hx)))),
    (same _).mp cover,count⟩,fun t hit => lower t ((same _).mpr hit)⟩

theorem minimum_none (es : Edges) : minimum es = none ↔
    ∃ part ∈ split es,¬ Bipartite part ∧ ∀ u ∈ vertices part,¬ Bipartite (Pivot.drop part [u]) := by
  simp [minimum,sum_costs_none,List.mem_map,Pivot.local_minimum_none]

theorem optimum_of_exact {q : Input} {n : Nat}
    (shape : pairOnly (residual (normalized q) (singles (normalized q))) = true)
    (best : Exact (edges (residual (normalized q) (singles (normalized q)))) n) :
    optimum q ((singles (normalized q)).length + n) := by
  let forced := singles (normalized q)
  obtain ⟨⟨s,within,cover,count⟩,lower⟩ := best
  have inside {x : Nat} (hit : x ∈ s) : x ∈ q.2 ∧ x ∉ forced :=
    residual_vertices shape (List.mem_toFinset.mp (within hit))
  have sep : Disjoint forced.toFinset s := Finset.disjoint_left.mpr
    (fun _ fixed selected => (inside selected).2 (List.mem_toFinset.mp fixed))
  have lengthEq : forced.toFinset.card = forced.length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  have legal : forced.toFinset ∪ s ⊆ q.2.toFinset :=
    Finset.union_subset (singles_allowed q) (fun _ h => List.mem_toFinset.mpr (inside h).1)
  refine ⟨⟨forced.toFinset ∪ s,legal,?_,by rw [Finset.card_union_of_disjoint sep,lengthEq,count]⟩,?_⟩
  · apply (normalized_exact legal).mp
    refine split_exact.mpr ⟨Finset.subset_union_left,?_⟩
    have left : (forced.toFinset ∪ s) \ forced.toFinset = s := by
      simp [Finset.sdiff_eq_self_of_disjoint sep.symm]
    rw [← show forced = singles (normalized q) from rfl,left]
    exact (pairs_exact shape).mp cover
  · intro t allowed hit
    obtain ⟨fixed,covers⟩ := split_exact.mp ((normalized_exact allowed).mpr hit)
    have bound : n ≤ (t \ forced.toFinset).card := lower _ ((pairs_exact shape).mpr covers)
    have size := Finset.card_sdiff_add_card_inter t forced.toFinset
    rw [Finset.inter_eq_right.mpr fixed,lengthEq] at size
    change (t \ forced.toFinset).card + forced.length = t.card at size
    change forced.length + n ≤ t.card
    omega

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
        have same : (singles (normalized q)).length + k = n := by simpa [h] using answer
        exact same ▸ optimum_of_exact shape (minimum_exact h)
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
      have best := cost_optimum h
      simp only [h,Option.map_some,Option.elim_some,Option.some.injEq] at answer
      rw [← answer,decide_eq_true_eq,optimum_grouped best]
    | none =>
      have empty : (normalized q.1).any List.isEmpty = true := by
        unfold cost at h
        dsimp only at h
        split at h
        · assumption
        · split at h
          · cases trial : minimum (edges (residual (normalized q.1) (singles (normalized q.1)))) <;>
              simp [trial] at h
          · contradiction
      exact PairCover.within_exact q (by simpa [h,PairCover.within,PairCover.solve,empty] using answer)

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

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components
