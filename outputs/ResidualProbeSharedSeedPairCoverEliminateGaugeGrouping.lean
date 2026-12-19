import ResidualProbeSharedSeedPairCoverEliminateGauge

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 20000
set_option maxHeartbeats 4600000

def canonical (ns : List Nat) (t : Table) : List Nat := project ns t.1

def scopeList (ts : Network) : List (List Nat) :=
  (ts.map (canonical (names ts))).dedup

def group (ts : Network) (scope : List Nat) : Network :=
  ts.filter (fun t => canonical (names ts) t == scope)

def joined (scope : List Nat) (part : Network) : Table :=
  tableOf 3 scope (fun key => if part.all (fun t => read key t == 0) then 0 else 1)

def merged (ts : Network) : Network := (scopeList ts).map (fun s => joined s (group ts s))

private theorem mem_canonical {ts : Network} {t : Table} (ht : t ∈ ts) {x : Nat} :
    x ∈ canonical (names ts) t ↔ x ∈ t.1 := by
  simp only [canonical,project,List.mem_filter,List.contains_iff_mem]
  exact ⟨And.right,fun hx => ⟨mem_names.mpr ⟨t,ht,hx⟩,hx⟩⟩

private theorem canonical_small {ts : Network} {t : Table} (ht : t ∈ ts) (small : Polarity.Bounded ts) :
    (canonical (names ts) t).length ≤ 3 := by
  have unique : (canonical (names ts) t).Nodup :=
    (List.nodup_dedup _).sublist List.filter_sublist
  exact (unique.length_le_of_subset (fun _ hx => (mem_canonical ht).mp hx)).trans (small t ht)

private theorem scope_small {ts : Network} {s : List Nat} (hs : s ∈ scopeList ts)
    (small : Polarity.Bounded ts) : s.length ≤ 3 := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  exact canonical_small ht small

private theorem joined_read {ts : Network} {s : List Nat} (hs : s ∈ scopeList ts)
    (small : Polarity.Bounded ts) (picked : List Nat) :
    read picked (joined s (group ts s)) = 0 ↔ ∀ t ∈ group ts s,read picked t = 0 := by
  rw [joined,tableOf_read (scope_small hs small)]
  have same (t : Table) (ht : t ∈ group ts s) :
      read (project s picked) t = read picked t := by
    obtain ⟨used,key⟩ := List.mem_filter.mp ht
    have eq : canonical (names ts) t = s := beq_iff_eq.mp key
    unfold read
    rw [project_congr (fun x hx => ?_)]
    have here : x ∈ s := eq ▸ (mem_canonical used).mpr hx
    simp [project,here]
  have check : ((group ts s).all (fun t => read (project s picked) t == 0)) = true ↔
      ∀ t ∈ group ts s,read picked t = 0 := by
    simp only [List.all_eq_true,beq_iff_eq]
    exact forall_congr' (fun t => forall_congr' (fun h => by rw [same t h]))
  by_cases yes : (group ts s).all (fun t => read (project s picked) t == 0) = true
  · simpa only [yes,ite_true,true_iff] using check
  · simp only [ite_eq_right yes,Nat.one_ne_zero,false_iff]
    exact fun h => yes (check.mpr h)

theorem merged_exact {ts : Network} (small : Polarity.Bounded ts) :
    Within 0 (merged ts) ↔ Within 0 ts := by
  have local_ (picked : List Nat) :
      (∀ f ∈ merged ts,read picked f = 0) ↔ ∀ t ∈ ts,read picked t = 0 := by
    constructor
    · intro all t ht
      let s := canonical (names ts) t
      have scope : s ∈ scopeList ts := List.mem_dedup.mpr (List.mem_map_of_mem ht)
      have member : t ∈ group ts s := List.mem_filter.mpr ⟨ht,beq_self_eq_true _⟩
      exact (joined_read scope small picked).mp (all _ (List.mem_map_of_mem scope)) t member
    · intro all f hf
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
      exact (joined_read hs small picked).mpr fun t ht => all t (List.mem_filter.mp ht).1
  unfold Within energy
  simp only [Nat.le_zero,List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map]
  exact exists_congr local_

theorem merged_bounded {ts : Network} (small : Polarity.Bounded ts) :
    Polarity.Bounded (merged ts) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact scope_small hs small

#print axioms merged_exact
#print axioms merged_bounded

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer
