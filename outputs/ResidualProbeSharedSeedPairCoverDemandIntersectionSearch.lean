import ResidualProbeSharedSeedPairCoverDemandIntersectionPlan

/-! Pairwise intersection search is complete for finding a single strictly profitable bridge. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection

open Cslib.Logic.PL Cslib.Complexity

theorem savings_iff (m k : Nat) :
    m+k < m*k ↔ 2 ≤ m ∧ 2 ≤ k ∧ (3 ≤ m ∨ 3 ≤ k) := by
  constructor
  · intro gain
    have first : 2 ≤ m := by
      by_contra! h
      interval_cases m <;> simp at gain
    have second : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at gain
    refine ⟨first,second,?_⟩
    by_contra! h
    have eqM : m = 2 := by omega
    have eqK : k = 2 := by omega
    simp [eqM,eqK] at gain
  · rintro ⟨first,second,large | large⟩
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le large
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le second
      nlinarith [Nat.zero_le (x*y)]
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le first
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le large
      nlinarith [Nat.zero_le (x*y)]

theorem mem_commonPorts {r t : Requirement} {x : Nat} :
    x ∈ commonPorts r t ↔ x ∈ r.2 ∧ x ∈ t.2 := by
  simp [commonPorts]

theorem candidates_count (keys : List Requirement) :
    (candidates keys).length = keys.length*keys.length := by
  have size (starts : List Requirement) :
      (starts.flatMap fun r => keys.map (commonPorts r)).length = starts.length*keys.length := by
    induction starts with
    | nil => simp
    | cons r tail prior => simp [List.flatMap_cons,prior,Nat.succ_mul,Nat.add_comm]
  exact size keys

theorem pair_complete {keys : List Requirement} {s : List Nat} (unique : keys.Nodup) (simple : s.Nodup)
    (gain : profitable keys s = true) :
    ∃ shared ∈ candidates keys, profitable keys shared = true := by
  let owners := keys.filter (shares s)
  have gainShape := (savings_iff s.length owners.length).mp (of_decide_eq_true gain)
  obtain ⟨width,used,direction⟩ := gainShape
  have two : ∃ r t tail, owners = r::t::tail := by
    cases listing : owners with
    | nil => simp [listing] at used
    | cons r rest =>
      cases rest with
      | nil => simp [listing] at used
      | cons t tail => exact ⟨r,t,tail,rfl⟩
  obtain ⟨r,t,tail,listing⟩ := two
  have firstOwner : r ∈ owners := by simp [listing]
  have secondOwner : t ∈ owners := by simp [listing]
  obtain ⟨inFirst,usesFirst⟩ := List.mem_filter.mp firstOwner
  obtain ⟨inSecond,usesSecond⟩ := List.mem_filter.mp secondOwner
  have distinct : r ≠ t := by
    have ownersUnique : owners.Nodup := unique.filter _
    rw [listing,List.nodup_cons] at ownersUnique
    intro equal
    exact ownersUnique.1 (by simp [equal])
  let common := commonPorts r t
  have covers : s ⊆ common :=
    fun _ x => mem_commonPorts.mpr ⟨(shares_iff.mp usesFirst).2 x,(shares_iff.mp usesSecond).2 x⟩
  have small := simple.length_le_of_subset covers
  have enoughPorts : 2 ≤ common.length := width.trans small
  have legalFirst : shares common r = true :=
    shares_iff.mpr ⟨(shares_iff.mp usesFirst).1,fun _ hx => (mem_commonPorts.mp hx).1⟩
  have legalSecond : shares common t = true :=
    shares_iff.mpr ⟨(shares_iff.mp usesSecond).1,fun _ hx => (mem_commonPorts.mp hx).2⟩
  have enoughOwners : 2 ≤ participantCount keys common := by
    have contains : [r,t] ⊆ keys.filter (shares common) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | other
      · exact List.mem_filter.mpr ⟨inFirst,legalFirst⟩
      · obtain rfl := List.mem_singleton.mp other
        exact List.mem_filter.mpr ⟨inSecond,legalSecond⟩
    exact (show [r,t].Nodup by simp [distinct]).length_le_of_subset contains
  have positive : 3 ≤ common.length ∨ 3 ≤ participantCount keys common := by
    by_cases wide : 3 ≤ common.length
    · exact .inl wide
    · have size : s.length = common.length := by omega
      have commonUnique : common.Nodup := List.nodup_dedup _
      have inclusion : s.toFinset ⊆ common.toFinset :=
        fun _ hx => List.mem_toFinset.mpr (covers (List.mem_toFinset.mp hx))
      have same : s.toFinset = common.toFinset := by
        apply Finset.eq_of_subset_of_card_le inclusion
        rw [List.toFinset_card_of_nodup simple,List.toFinset_card_of_nodup commonUnique,size]
      have back : common ⊆ s :=
        fun _ hx => List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr hx)
      have equal (key : Requirement) : shares common key = shares s key := by
        apply Bool.eq_iff_iff.mpr
        rw [shares_iff,shares_iff]
        exact ⟨fun h => ⟨h.1,fun _ hx => h.2 (covers hx)⟩,
          fun h => ⟨h.1,fun _ hx => h.2 (back hx)⟩⟩
      have count : participantCount keys common = owners.length := by
        unfold participantCount
        rw [show shares common = shares s from funext equal]
      have many : 3 ≤ owners.length := direction.resolve_left (by omega)
      exact .inr (count.symm ▸ many)
  refine ⟨common,List.mem_flatMap.mpr ⟨r,inFirst,List.mem_map_of_mem inSecond⟩,?_⟩
  exact decide_eq_true ((savings_iff _ _).mpr ⟨enoughPorts,enoughOwners,positive⟩)

theorem choose_none {keys : List Requirement} (unique : keys.Nodup) :
    choose keys = none ↔ ∀ s, s.Nodup → profitable keys s = false := by
  constructor
  · intro missed s simple
    cases hit : profitable keys s with
    | false => rfl
    | true =>
      obtain ⟨r,hr,improves⟩ := pair_complete unique simple hit
      exact (List.find?_eq_none.mp missed r hr improves).elim
  · intro all
    apply List.find?_eq_none.mpr
    intro s hs
    obtain ⟨r,_,set⟩ := List.mem_flatMap.mp hs
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp set
    rw [all (commonPorts r t) (List.nodup_dedup _)]
    decide

theorem choose_plan_none (g : Edges) (p : CoverSeparator.Plan) :
    choose (requirements g p) = none ↔ ∀ s, s.Nodup → profitable (requirements g p) s = false :=
  choose_none (List.nodup_dedup _)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection
