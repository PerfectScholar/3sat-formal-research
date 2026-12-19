import ResidualProbeSharedSeedPairCoverSharedDemandPlan

/-! A single repeated requirement can make elimination complete at width one. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand

open Cslib.Logic.PL Cslib.Complexity Function
open CoverEliminate (Network names boundary mem_boundary mem_names mem_bucket mem_outside advance select
  settle settle_stuck select_some decideWithin energy)
open CoverSeparator (Plan Checked)
open TwinQuotient (WeightedQuery weightedWithin)

def StarScopes (hub : Nat) (ts : Network) : Prop :=
  ∀ t ∈ ts, ∀ x ∈ t.1, ∀ y ∈ t.1, x = hub ∨ y = hub ∨ x = y

private theorem into_bucket {ts : Network} {v x : Nat} (h : x ∈ boundary ts v) :
    ∃ t ∈ ts, v ∈ t.1 ∧ x ∈ t.1 := by
  obtain ⟨t,found,used⟩ := mem_names.mp (mem_boundary.mp h).1
  obtain ⟨there,touches⟩ := mem_bucket.mp found
  exact ⟨t,there,touches,used⟩

theorem star_pivot {hub : Nat} {ts : Network} (star : StarScopes hub ts) (active : names ts ≠ []) :
    ∃ v ∈ names ts, (boundary ts v).length ≤ 1 := by
  by_cases leaf : ∃ v ∈ names ts, v ≠ hub
  · obtain ⟨v,hv,different⟩ := leaf
    have sub : boundary ts v ⊆ [hub] := by
      intro x hx
      obtain ⟨t,found,atV,atX⟩ := into_bucket hx
      have equal := ((star t found v atV x atX).resolve_left different).resolve_right
        (fun h => (mem_boundary.mp hx).2 h.symm)
      exact List.mem_singleton.mpr equal
    have unique : (boundary ts v).Nodup := (List.nodup_dedup _).filter _
    exact ⟨v,hv,unique.length_le_of_subset sub⟩
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ active
    have sub : boundary ts v ⊆ ([] : List Nat) := by
      intro x hx
      obtain ⟨t,found,_,used⟩ := into_bucket hx
      have vx : x = hub := by
        by_contra no
        exact leaf ⟨x,mem_names.mpr ⟨t,found,used⟩,no⟩
      have vv : v = hub := by
        by_contra no
        exact leaf ⟨v,hv,no⟩
      exact ((mem_boundary.mp hx).2 (vx.trans vv.symm)).elim
    have unique : (boundary ts v).Nodup := (List.nodup_dedup _).filter _
    exact ⟨v,hv,(unique.length_le_of_subset sub).trans (by decide)⟩

theorem advance_star {hub : Nat} {ts : Network} (limit : Nat) (star : StarScopes hub ts) :
    StarScopes hub (advance limit 1 ts) := by
  cases found : select 1 ts with
  | none => simpa [advance,found] using star
  | some v =>
    intro t ht x hx y hy
    simp only [advance,found,Option.elim_some,List.mem_cons] at ht
    rcases ht with rfl | other
    · apply Or.inr; apply Or.inr
      by_contra different
      have members : [x,y] ⊆ boundary ts v := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | last
        · exact hx
        · obtain rfl := List.mem_singleton.mp last
          exact hy
      have full := (show [x,y].Nodup by simp [different]).length_le_of_subset members
      have small := (select_some found).2
      simp only [List.length_cons,List.length_nil] at full
      omega
    · exact star t (mem_outside.mp other).1 x hx y hy

theorem settle_star {hub : Nat} {ts : Network} (limit : Nat) (star : StarScopes hub ts) :
    names (settle limit 1 ts) = [] := by
  have preserved (n : Nat) : StarScopes hub ((advance limit 1)^[n] ts) := by
    induction n with
    | zero => exact star
    | succ n ih =>
      rw [iterate_succ_apply']
      exact advance_star limit ih
  by_contra active
  obtain ⟨v,hv,small⟩ := star_pivot (preserved _) active
  exact List.find?_eq_none.mp (settle_stuck limit 1 ts) v hv (decide_eq_true small)

theorem factorTable_rows {cap : Nat} {g : Edges} {p : Plan} {f : CoverAdditive.Factor}
    (fits : f.1.length ≤ cap) :
    (wiredTable cap (wire g p.1.1 (requirements g p) f) f.2).2.length ≤ 2^cap := by
  rw [wiredTable_agrees]
  have small := (factorFlags_bound g p f).trans fits
  change ((Pendant.alternatives cap (factorFlags g p f)).map _).length ≤ _
  rw [List.length_map,Pendant.alternatives_complete small,List.length_sublists']
  exact Nat.pow_le_pow_right (by decide) small

theorem singleton_obligations (r : Requirement) :
    (obligations [r]).length = if r.1 then 1 else r.2.length := by
  cases kind : r.1 <;> simp [obligations,forceEdges,kind]

theorem costTables_rows {cap width : Nat} {q : WeightedQuery} {p : Plan}
    (plan : Checked q (vertices q.1.1) width cap p) :
    ((costTables cap q p).map (fun t => t.2.length)).sum ≤
      2*p.1.1.length + 4*(p.1.2.length+(obligations (requirements q.1.1 p)).length) + 2^cap*p.2.length := by
  have total {A : Type} (xs : List A) (rows : A → Nat) (cap : Nat)
      (bound : ∀ x ∈ xs, rows x ≤ cap) : (xs.map rows).sum ≤ cap*xs.length := by
    induction xs with
    | nil => simp
    | cons x rest prior =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      have first := bound x List.mem_cons_self
      have restBound := prior (fun y hy => bound y (List.mem_cons_of_mem _ hy))
      omega
  have cut : ((p.1.1.map (cutTable q.1.2)).map (fun t => t.2.length)).sum ≤ 2*p.1.1.length := by
    rw [List.map_map]
    apply total
    intro x _
    change ((Pendant.alternatives 1 [original x]).map _).length ≤ 2
    rw [List.length_map,Pendant.alternatives_complete (by simp),List.length_sublists']
    simp
  let keys := requirements q.1.1 p
  have hard : (((hardEdges keys p).map (CoverEliminate.edgeTable q.2)).map (fun t => t.2.length)).sum ≤
      4*(p.1.2.length+(obligations keys).length) := by
    have count : (hardEdges keys p).length = p.1.2.length+(obligations keys).length := by
      simp [hardEdges]
    rw [List.map_map,← count]
    apply total
    intro e _
    have fit : [e.1,e.2].dedup.length ≤ 2 := (List.dedup_sublist _).length_le.trans (by simp)
    change ((Pendant.alternatives 2 [e.1,e.2].dedup).map _).length ≤ 4
    rw [List.length_map,Pendant.alternatives_complete fit,List.length_sublists']
    exact Nat.pow_le_pow_right (by decide) fit
  have pieces : ((p.2.map (fun f => wiredTable cap (wire q.1.1 p.1.1 keys f) f.2)).map
      (fun t => t.2.length)).sum ≤ 2^cap*p.2.length := by
    rw [List.map_map]
    apply total
    intro f used
    exact factorTable_rows (cached_width plan.cached f used)
  simp only [costTables,List.map_append,List.sum_append]
  exact Nat.add_le_add (Nat.add_le_add cut hard) pieces

theorem tables_star {cap : Nat} {q : WeightedQuery} {p : Plan} {hub : Nat}
    (retained : p.1.2 = [])
    (one : ∀ r ∈ requirements q.1.1 p, flag (requirements q.1.1 p) r = hub) :
    StarScopes hub (costTables cap q p) := by
  let keys := requirements q.1.1 p
  intro t ht x hx y hy
  rcases List.mem_append.mp ht with front | factors
  · rcases List.mem_append.mp front with unary | hard
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp unary
      exact .inr (.inr ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm))
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hard
      have fromObligation : e ∈ obligations keys := by simpa [hardEdges,retained,keys] using he
      obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp fromObligation
      have hasHub : e.1 = hub ∨ e.2 = hub := by
        cases h : r.1 with
        | true =>
          have eq : e = (flag keys r,flag keys r) := by simpa [forceEdges,h] using used
          exact .inr ((congrArg Prod.snd eq).trans (one r hr))
        | false =>
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp (by simpa [forceEdges,h] using used)
          exact .inr (one r hr)
      change x ∈ [e.1,e.2].dedup at hx
      change y ∈ [e.1,e.2].dedup at hy
      have xx : x = e.1 ∨ x = e.2 := by simpa using hx
      have yy : y = e.1 ∨ y = e.2 := by simpa using hy
      rcases xx with rfl | rfl <;> rcases yy with rfl | rfl <;> tauto
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp factors
    change x ∈ (wiredTable cap (wire q.1.1 p.1.1 keys f) f.2).1 at hx
    rw [wiredTable_agrees] at hx
    change x ∈ factorFlags q.1.1 p f at hx
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    exact .inl (eq.symm.trans (one _ (requirement_mem hf hv)))

theorem one_requirement_decided {cap w : Nat} {q : WeightedQuery} {p : Plan} {hub : Nat}
    (plan : Checked q (vertices q.1.1) w cap p) (retained : p.1.2 = [])
    (one : ∀ r ∈ requirements q.1.1 p, flag (requirements q.1.1 p) r = hub) :
    ∃ b, decideWithin 1 q.2 (costTables cap q p) = some b ∧ (b = true ↔ weightedWithin q) := by
  have empty := settle_star q.2 (tables_star (cap := cap) retained one)
  have answer : decideWithin 1 q.2 (costTables cap q p) =
      some (decide (energy (settle q.2 1 (costTables cap q p)) [] ≤ q.2)) := by
    simp [decideWithin,empty]
  exact ⟨_,answer,(CoverEliminate.decideWithin_exact answer).trans ((tables_exact plan).trans (plan_exact plan))⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand
