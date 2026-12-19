import ResidualWideRelativeColourTwinCore

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open ColourApexFold (Graph)
open ColourApexFold.OpenTwinQuotient

set_option maxHeartbeats 300000

attribute [local irreducible] collapse padded representative recoverCore

theorem recovered_core_cardinality (g : Graph) :
    (recoverCore (padded g)).1.length = g.1.dedup.length := by
  have first : (recoverCore (padded g)).1.Nodup := by
    unfold recoverCore stripPrivate
    exact List.nodup_dedup _
  have second := List.nodup_dedup g.1
  apply Nat.le_antisymm
  · exact first.length_le_of_subset (fun _ h => List.mem_dedup.mpr (recovered_core_vertices.mp h))
  · exact second.length_le_of_subset (fun _ h => recovered_core_vertices.mpr (List.mem_dedup.mp h))

theorem distinct_padding_roots (g : Graph) : (roots g).dedup.length = g.1.dedup.length + 1 := by
  have fresh : 0 ∉ g.1.map Nat.succ := by simp
  unfold roots
  rw [List.dedup_cons_of_notMem fresh,List.dedup_map_of_injective Nat.succ_injective,List.length_cons,List.length_map]

private theorem parts_nodup (r : Nat) : (parts r).Nodup := by
  have within (b : Bool) : (side r b).Nodup :=
    (List.nodup_finRange 3).map (fun _ _ eq => (copy_eq.mp eq).2.2)
  refine List.nodup_append.mpr ⟨within false,within true,?_⟩
  intro u hu v hv eq
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  exact (show false ≠ true by decide) (copy_eq.mp eq).2.1

private theorem parts_name {r v : Nat} (inPart : v ∈ parts r) :
    ∃ b : Bool,∃ c : Color,v = copy r b c := by
  rcases List.mem_append.mp inPart with front | back
  · obtain ⟨c,_,eq⟩ := List.mem_map.mp front
    exact ⟨false,c,eq.symm⟩
  · obtain ⟨c,_,eq⟩ := List.mem_map.mp back
    exact ⟨true,c,eq.symm⟩

private theorem parts_flat_length (rs : List Nat) : (rs.flatMap parts).length = 6 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have localSize : (parts r).length = 6 := by simp [parts,side]
    omega

theorem padding_cardinality (g : Graph) :
    (padded g).1.length = 6 * (g.1.dedup.length + 1) := by
  let all := (roots g).dedup.flatMap parts
  have unique : all.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun r _ => parts_nodup r,(List.nodup_dedup _).imp ?_⟩
    intro r s diff
    apply List.disjoint_left.mpr
    intro v hv hw
    obtain ⟨b,c,hc⟩ := parts_name hv
    obtain ⟨p,d,hd⟩ := parts_name hw
    exact diff (copy_eq.mp (hc.symm.trans hd)).1
  have same : (padded g).1.length = all.length := by
    unfold padded
    apply Nat.le_antisymm
    · apply (List.nodup_dedup _).length_le_of_subset
      intro v hv
      obtain ⟨r,hr,inPart⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hv)
      exact List.mem_flatMap.mpr ⟨r,List.mem_dedup.mpr hr,inPart⟩
    · apply unique.length_le_of_subset
      intro v hv
      obtain ⟨r,hr,inPart⟩ := List.mem_flatMap.mp hv
      exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,List.mem_dedup.mp hr,inPart⟩)
  rw [same]
  exact (parts_flat_length _).trans (congrArg (6 * ·) (distinct_padding_roots g))

theorem collapsed_padding_cardinality (g : Graph) :
    (collapse (padded g)).1.length = 2 * (g.1.dedup.length + 1) := by
  let name (p : Bool) (r : Nat) := representative (padded g) (copy r p 0)
  let chosen (p : Bool) := (roots g).dedup.map (name p)
  have distinguishes {r s : Nat} {p q : Bool} (hr : r ∈ roots g) (hs : s ∈ roots g)
      (same : name p r = name q s) : r = s ∧ p = q := by
    apply (padded_neighbourhood_class hr hs p q 0 0).mp
    exact (representatives_equal_iff (vertex_mem hr p 0) (vertex_mem hs q 0)).mp same
  have unique (p : Bool) : (chosen p).Nodup :=
    (List.nodup_dedup _).map_on (fun _ hr _ hs eq =>
      (distinguishes (List.mem_dedup.mp hr) (List.mem_dedup.mp hs) eq).1)
  have uniqueBoth : (chosen false ++ chosen true).Nodup := by
    refine List.nodup_append.mpr ⟨unique false,unique true,?_⟩
    intro a ha b hb eq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
    exact (show false ≠ true by decide) (distinguishes (List.mem_dedup.mp hr) (List.mem_dedup.mp hs) eq).2
  have cover {v : Nat} (hv : v ∈ (collapse (padded g)).1) : v ∈ chosen false ++ chosen true := by
    obtain ⟨present,fixed⟩ := collapsed_vertices.mp hv
    obtain ⟨r,hr,p,c,eq⟩ := padded_vertex_form present
    have same : name p r = v :=
      ((representatives_equal_iff (vertex_mem hr p 0) present).mpr
        (fun w _ => by rw [eq]; exact padded_copy_neighbours g r p 0 c w)).trans fixed
    have inSide : v ∈ chosen p := List.mem_map.mpr ⟨r,List.mem_dedup.mpr hr,same⟩
    cases p
    · exact List.mem_append_left _ inSide
    · exact List.mem_append_right _ inSide
  have present (p : Bool) {v : Nat} (hv : v ∈ chosen p) : v ∈ (collapse (padded g)).1 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    exact representative_survives (vertex_mem (List.mem_dedup.mp hr) p 0)
  have collapsedUnique : (collapse (padded g)).1.Nodup := by
    unfold collapse
    exact List.nodup_dedup _
  have sameLength : (collapse (padded g)).1.length = (chosen false ++ chosen true).length :=
    Nat.le_antisymm (collapsedUnique.length_le_of_subset (fun _ => cover))
      (uniqueBoth.length_le_of_subset (fun _ hv => (List.mem_append.mp hv).elim (present false) (present true)))
  rw [sameLength,List.length_append]
  simp only [chosen,List.length_map,distinct_padding_roots]
  omega

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
