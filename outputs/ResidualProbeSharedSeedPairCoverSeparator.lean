import ResidualProbeSharedSeedPairCoverAdditiveCoverage

/-! Fix the separator's selected vertices, then reuse one additive decomposition. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverSeparator

open Cslib.Logic.PL Cslib.Complexity
open DoubleCover.Tie.FixedPoint (Adjoins)
open Leaves.Closure.Joint.Neighborhood.Crown (incident incident_iff)
open CoverPlateau (LocalCover LocalMin demand ports inner score)
open TwinQuotient (WeightedQuery)

def remaining (region cut : List Nat) : List Nat :=
  region.filter fun x => !cut.contains x

theorem remaining_set (region cut : List Nat) :
    (remaining region cut).toFinset = region.toFinset \ cut.toFinset := by
  ext x
  simp [remaining,Finset.mem_sdiff]

theorem remaining_subset {region cut : List Nat} : remaining region cut ⊆ region :=
  fun _ h => (List.mem_filter.mp h).1

def retained (g : Edges) (region cut : List Nat) : Edges :=
  Pivot.drop (incident g region) (remaining region cut)

theorem inner_incident {g : Edges} {region sub : List Nat} (within : sub ⊆ region) :
    inner (incident g region) sub = inner g sub := by
  let test : Nat × Nat → Bool := fun e => sub.contains e.1 && sub.contains e.2
  change ((incident g region).filter test) = g.filter test
  unfold incident
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases h : test e = true
  · have edges : e.1 ∈ sub ∧ e.2 ∈ sub := by simpa [test,Bool.and_eq_true] using h
    simpa [h] using (Or.inl (within edges.1) : e.1 ∈ region ∨ e.2 ∈ region)
  · have no : test e = false := Bool.eq_false_iff.mpr h
    simp [no]

private theorem adjoins_incident {g : Edges} {region : List Nat} {z x : Nat} (hx : x ∈ region) :
    Adjoins (incident g region) z x ↔ Adjoins g z x := by
  constructor
  · intro h
    exact h.imp (fun e => (incident_iff.mp e).1) (fun e => (incident_iff.mp e).1)
  · intro h
    exact h.imp (fun e => incident_iff.mpr ⟨e,.inr hx⟩) (fun e => incident_iff.mpr ⟨e,.inl hx⟩)

theorem demand_incident {g : Edges} {region sub : List Nat} (within : sub ⊆ region) (o : Finset Nat) :
    demand (incident g region) sub o = demand g sub o := by
  have port (z : Nat) : z ∈ ports (incident g region) sub ↔ z ∈ ports g sub := by
    rw [CoverPlateau.mem_ports,CoverPlateau.mem_ports]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨x,h,edge⟩
      exact ⟨x,h,(adjoins_incident (within h)).mp edge⟩
    · rintro ⟨x,h,edge⟩
      exact ⟨x,h,(adjoins_incident (within h)).mpr edge⟩
  ext x
  simp only [CoverPlateau.mem_demand,port]
  refine and_congr_right fun hx => ?_
  simp only [adjoins_incident (within hx)]

theorem local_incident {g : Edges} {region sub : List Nat}
    (within : sub ⊆ region) (o s : Finset Nat) :
    LocalCover (incident g region) sub (demand (incident g region) sub o) s ↔
      LocalCover g sub (demand g sub o) s := by
  simp only [LocalCover,inner_incident within,demand_incident within]

private theorem cover_adj {g : Edges} {s : Finset Nat} {x z : Nat}
    (cover : edgeCover g s) (edge : Adjoins g x z) : x ∈ s ∨ z ∈ s :=
  edge.elim (cover (x,z)) (fun he => (cover (z,x) he).symm)

private theorem incident_outer_empty (g : Edges) (region : List Nat) :
    Pivot.drop (incident g region) region = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨h,a,b⟩ := Pivot.drop_iff.mp he
  exact (incident_iff.mp h).2.elim a b

theorem region_cover {g : Edges} {region : List Nat} {o s : Finset Nat}
    (inside : s ⊆ region.toFinset) (dis : Disjoint o region.toFinset) :
    edgeCover (incident g region) (o ∪ s) ↔ LocalCover g region (demand g region o) s := by
  have whole : region ⊆ region := fun _ h => h
  constructor
  · intro hit
    refine ⟨inside,?_,?_⟩
    · intro x hx
      obtain ⟨localName,z,port,absent,edge⟩ := CoverPlateau.mem_demand.mp hx
      have zOut := (CoverPlateau.mem_ports.mp port).1
      have zMissing : z ∉ o ∪ s := fun h =>
        (Finset.mem_union.mp h).elim absent (fun hs => zOut (List.mem_toFinset.mp (inside hs)))
      have xSelected := (cover_adj hit ((adjoins_incident localName).mpr edge)).resolve_left zMissing
      exact (Finset.mem_union.mp xSelected).resolve_left
        (fun ho => Finset.disjoint_left.mp dis ho (List.mem_toFinset.mpr localName))
    · intro e he
      obtain ⟨hg,ha,hb⟩ := CoverPlateau.mem_inner.mp he
      have selected := hit e (incident_iff.mpr ⟨hg,.inl ha⟩)
      exact selected.imp
        (fun a => (Finset.mem_union.mp a).resolve_left
          (fun ho => Finset.disjoint_left.mp dis ho (List.mem_toFinset.mpr ha)))
        (fun b => (Finset.mem_union.mp b).resolve_left
          (fun ho => Finset.disjoint_left.mp dis ho (List.mem_toFinset.mpr hb)))
  · intro h
    apply CoverPlateau.original_join (xs := region)
    · rw [incident_outer_empty]
      simp [edgeCover]
    · exact (local_incident whole o s).mpr h

theorem join_separator {g : Edges} {region cut : List Nat} {o chosen branch : Finset Nat}
    (within : cut.toFinset ⊆ region.toFinset) (selected : chosen ⊆ cut.toFinset)
    (outside : Disjoint o region.toFinset)
    (admitted : edgeCover (retained g region cut) (o ∪ chosen))
    (rest : LocalCover g (remaining region cut) (demand g (remaining region cut) (o ∪ chosen)) branch) :
    LocalCover g region (demand g region o) (chosen ∪ branch) := by
  have inside : chosen ∪ branch ⊆ region.toFinset := by
    refine Finset.union_subset (selected.trans within) (rest.1.trans ?_)
    rw [remaining_set]
    exact Finset.sdiff_subset
  apply (region_cover inside outside).mp
  rw [← Finset.union_assoc]
  exact CoverPlateau.original_join admitted ((local_incident remaining_subset _ _).mpr rest)

theorem split_separator {g : Edges} {region cut : List Nat} {o s : Finset Nat}
    (outside : Disjoint o region.toFinset) (whole : LocalCover g region (demand g region o) s) :
    edgeCover (retained g region cut) (o ∪ s ∩ cut.toFinset) ∧
    LocalCover g (remaining region cut)
      (demand g (remaining region cut) (o ∪ s ∩ cut.toFinset)) (s ∩ (remaining region cut).toFinset) := by
  have fromAll := (region_cover whole.1 outside).mpr whole
  obtain ⟨outer,branch⟩ := CoverPlateau.original_split (xs := remaining region cut) fromAll
  have fixExterior : (o ∪ s) \ (remaining region cut).toFinset = o ∪ (s ∩ cut.toFinset) := by
    rw [remaining_set]
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
    have fromS : x ∈ s → x ∈ region.toFinset := fun h => whole.1 h
    have fromO : x ∈ o → x ∉ region.toFinset := fun h => Finset.disjoint_left.mp outside h
    tauto
  have fixBranch : (o ∪ s) ∩ (remaining region cut).toFinset = s ∩ (remaining region cut).toFinset := by
    rw [remaining_set]
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
    have fromO : x ∈ o → x ∉ region.toFinset := fun h => Finset.disjoint_left.mp outside h
    tauto
  rw [fixExterior] at outer
  rw [fixExterior,fixBranch] at branch
  exact ⟨outer,(local_incident remaining_subset _ _).mp branch⟩

theorem separator_score (table : Edges) {region cut : List Nat} {s : Finset Nat}
    (legal : s ⊆ region.toFinset) :
    score table s = score table (s ∩ cut.toFinset) + score table (s ∩ (remaining region cut).toFinset) := by
  rw [remaining_set]
  have apart : Disjoint (s ∩ cut.toFinset) (s ∩ (region.toFinset \ cut.toFinset)) :=
    Finset.disjoint_left.mpr (fun _ a b => (Finset.mem_sdiff.mp (Finset.mem_inter.mp b).2).2
      (Finset.mem_inter.mp a).2)
  unfold score
  rw [← Finset.sum_union apart]
  congr 1
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
  have fromS : x ∈ s → x ∈ region.toFinset := fun h => legal h
  tauto

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverSeparator
