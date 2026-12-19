import ResidualSemanticSupportPrivateWitnessFusionFamilyDefault

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family

set_option maxHeartbeats 2100000
set_option maxRecDepth 18500

structure DisjointOffers {n : Nat} (ts : State) (jobs : Fin n → Job) : Prop where
  keyed : Keyed ts
  live : ∀ i, Live ts (jobs i)
  apart : ∀ i j, i ≠ j → Apart (jobs i) (jobs j)
  candidate_ok : ∀ i, candidate (jobs i) = true

namespace DisjointOffers

def select {n : Nat} (jobs : Fin n → Job) (flags : Fin n → Bool) : List Job :=
  ((List.finRange n).filter flags).map jobs

theorem named {n : Nat} {jobs : Fin n → Job} {flags : Fin n → Bool} {p : Job}
    (live : p ∈ select jobs flags) : ∃ i, flags i = true ∧ p = jobs i := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp live
  exact ⟨i,(List.mem_filter.mp hi).2,eq.symm⟩

private theorem selected {n : Nat} {jobs : Fin n → Job} {flags : Fin n → Bool} {i : Fin n}
    (yes : flags i = true) : jobs i ∈ select jobs flags :=
  List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,yes⟩,rfl⟩

theorem size {n : Nat} (jobs : Fin n → Job) (flags : Fin n → Bool) :
    (select jobs flags).length ≤ n := by
  simp only [select,List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem ready {n : Nat} {ts : State} {jobs : Fin n → Job} (plan : DisjointOffers ts jobs)
    (flags : Fin n → Bool) : Ready ts ts (select jobs flags) := by
  refine ⟨plan.keyed,List.pairwise_map.mpr (((List.nodup_finRange n).filter flags).imp
    (fun h => plan.apart _ _ h)),?_⟩
  intro p live
  obtain ⟨i,_,rfl⟩ := named live
  exact ⟨plan.live i,rfl⟩

theorem right_key {n : Nat} {ts : State} {jobs : Fin n → Job} (plan : DisjointOffers ts jobs)
    (flags : Fin n → Bool) (i : Fin n) :
    (jobs i).2.2 ∈ (run ts (select jobs flags)).map Prod.snd ↔ flags i = false := by
  have left_off (j : Fin n) : (jobs j).1.2 ≠ (jobs i).2.2 := by
    by_cases eq : i = j
    · subst j
      exact (plan.live i).2.2
    · exact (plan.apart i j eq).2.1
  rw [run_decompose (plan.ready flags),List.map_append,List.mem_append]
  have noSummary : ¬ (jobs i).2.2 ∈ ((select jobs flags).map (summary ts)).reverse.map Prod.snd := by
    intro existsKey
    obtain ⟨c,hc,key⟩ := List.mem_map.mp existsKey
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    obtain ⟨j,_,rfl⟩ := named hp
    subst c
    exact left_off j key
  rw [or_iff_right noSummary]
  constructor
  · intro preserved
    obtain ⟨c,hc,key⟩ := List.mem_map.mp preserved
    have keeps := (List.mem_filter.mp hc).2
    cases h : flags i
    · rfl
    · have stays := List.all_eq_true.mp keeps (jobs i) (selected h)
      simp [key] at stays
  · intro off
    refine List.mem_map.mpr ⟨(jobs i).2,List.mem_filter.mpr ⟨(plan.live i).2.1,?_⟩,rfl⟩
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨j,hj,rfl⟩ := named hp
    have apart : i ≠ j := by rintro rfl; simp [off] at hj
    exact Bool.and_eq_true_iff.mpr
      ⟨bne_iff_ne.mpr (left_off j).symm,bne_iff_ne.mpr (plan.apart i j apart).2.2.2.symm⟩

theorem reachable {n cap : Nat} {ts : State} {jobs : Fin n → Job} (plan : DisjointOffers ts jobs)
    (flags : Fin n → Bool) (fits : ∀ t ∈ prefixes ts (select jobs flags), bits t ≤ cap) :
    ∃ es, ReachedWithin ts cap es ∧ state es = run ts (select jobs flags) := by
  have live := plan.ready flags
  have on (p : Job) (hp : p ∈ select jobs flags) : candidate p = true := by
    obtain ⟨i,_,rfl⟩ := named hp
    exact plan.candidate_ok i
  have seeded : From ts (seed ts) := .initial plan.keyed
  obtain ⟨es,history,form⟩ := lifted_run seeded ((seed_state ts).symm ▸ live) on
  rw [seed_state] at form
  exact ⟨es,⟨select jobs flags,live,on,fits,history,form⟩,form⟩

theorem lower {n cap : Nat} {ts : State} {jobs : Fin n → Job} (plan : DisjointOffers ts jobs)
    (fits : ∀ flags : Fin n → Bool, ∀ t ∈ prefixes ts (select jobs flags), bits t ≤ cap)
    (pool : List Layout) (represents : ∀ es, ReachedWithin ts cap es →
      ∃ fs ∈ pool, SamePartition es fs) : 2^n ≤ pool.length := by
  let witness (f : Fin n → Bool) := Classical.choose (plan.reachable f (fits f))
  have trace (f : Fin n → Bool) : ReachedWithin ts cap (witness f) ∧
      state (witness f) = run ts (select jobs f) :=
    Classical.choose_spec (plan.reachable f (fits f))
  refine partition_pool_lower pool witness (fun f => represents _ (trace f).1) ?_
  intro f g equivalent
  funext i
  have key := keys_preserved equivalent (jobs i).2.2
  rw [(trace f).2,(trace g).2,plan.right_key,plan.right_key] at key
  simpa using key

end DisjointOffers
end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family
