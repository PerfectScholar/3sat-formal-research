import ResidualColourCrownSideRegularize

namespace CanonicalResidual.ColourApexFold.CrownSideRegularize

open CrownRecovery (neighbours degree mem_neighbours neighbours_unique minimum mem_minimum)

set_option maxHeartbeats 1000000

private abbrev owner (s : Site) := s.2.1
private abbrev tag (s : Site) := s.1
private abbrev slot (s : Site) := s.2.2.1
private abbrev index (s : Site) := s.2.2.2.2

private theorem mapped_owner (r : List Nat) (b : Bool) (v : Nat) : owner (mapped r b v) = v := by
  by_cases inside : v ∈ r <;> simp [mapped,inside,root,outer]

private theorem mapped_name_injective (r : List Nat) (b : Bool) : Function.Injective (fun v => name (mapped r b v)) := by
  intro v w eq
  have same := congrArg owner (name_injective eq)
  simpa only [mapped_owner] using same

private theorem distinct_chamber_slot (v : Nat) (b : Bool) : Function.Injective (fun k => name (chamber v k b 0)) :=
  fun _ _ eq => congrArg slot (name_injective eq)

private theorem distinct_chamber_index (v k : Nat) (b : Bool) : Function.Injective (fun j => name (chamber v k b j)) :=
  fun _ _ eq => congrArg index (name_injective eq)

private theorem distinct_ballast_index (v : Nat) (b : Bool) : Function.Injective (fun j => name (ballast v b j)) :=
  fun _ _ eq => congrArg index (name_injective eq)

private theorem mass_of_same {s t : List Nat} (da : s.Nodup) (db : t.Nodup) (same : ∀ x,x ∈ s ↔ x ∈ t) :
    s.length = t.length := Nat.le_antisymm (da.length_le_of_subset fun x => (same x).mp)
      (db.length_le_of_subset fun x => (same x).mpr)

private theorem edge_live {g : Graph} {r : List Nat} {a b : Site} (ha : a ∈ sites g r) (hb : b ∈ sites g r)
    (adj : joined g a b = true) : name b ∈ neighbours (build g r) (name a) :=
  mem_neighbours.mpr ⟨built_live.mpr ⟨b,hb,rfl⟩,(joined_exact ha hb).mpr adj⟩

theorem root_degree {g : Graph} {r : List Nat} {v : Nat} (contained : r ⊆ g.1) (hv : v ∈ r) (b : Bool) :
    degree (build g r) (name (root v b)) = target g := by
  let original := (neighbours g v).map (fun w => name (mapped r b w))
  let extra := (List.range (deficit g v)).map (fun k => name (chamber v k b 0))
  have first : original.Nodup := (neighbours_unique g v).map (mapped_name_injective r b)
  have second : extra.Nodup := List.nodup_range.map (distinct_chamber_slot v b)
  have total : (original ++ extra).Nodup := List.nodup_append.mpr ⟨first,second,by
    intro a ha q hq eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
    have tagEq := congrArg tag (name_injective eq)
    by_cases inside : x ∈ r <;> simp [mapped,inside,root,outer,chamber,tag] at tagEq⟩
  have same (x : Nat) : x ∈ neighbours (build g r) (name (root v b)) ↔ x ∈ original ++ extra := by
    constructor
    · intro takes
      obtain ⟨live,link⟩ := mem_neighbours.mp takes
      obtain ⟨s,hs,rfl⟩ := built_live.mp live
      have edge := (joined_exact (root_live hv b) hs).mp link
      rcases live_cases.mp hs with ⟨w,hw,i,rfl⟩ | ⟨w,hw,k,hk,i,j,hj,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,i,j,hj,rfl⟩
      · obtain ⟨rfl,hit⟩ := root_root.mp edge
        apply List.mem_append_left extra
        exact List.mem_map.mpr ⟨w,mem_neighbours.mpr ⟨contained hw,hit⟩,by simp [mapped,hw]⟩
      · obtain ⟨rfl,rfl,rfl⟩ := root_chamber.mp edge
        exact List.mem_append_right original (List.mem_map_of_mem (List.mem_range.mpr hk))
      · apply List.mem_append_left extra
        exact List.mem_map.mpr ⟨w,mem_neighbours.mpr ⟨hw,root_outer.mp edge⟩,by simp [mapped,out]⟩
      · rw [root_ballast] at edge
        contradiction
    · intro expected
      rcases List.mem_append.mp expected with old | more
      · obtain ⟨w,how,rfl⟩ := List.mem_map.mp old
        obtain ⟨live,edge⟩ := mem_neighbours.mp how
        have hit := (mapped_adjacent (r := r) (contained hv) live b).mpr edge
        rw [show mapped r b v = root v b by simp [mapped,hv]] at hit
        exact mem_neighbours.mpr ⟨built_live.mpr ⟨_,mapped_live live b,rfl⟩,hit⟩
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp more
        exact edge_live (root_live hv b) (chamber_live hv (List.mem_range.mp hk) b (by simp [target]))
          (root_chamber.mpr ⟨rfl,rfl,rfl⟩)
  have degreeCount := mass_of_same (neighbours_unique _ _) total same
  have size : degree (build g r) (name (root v b)) = degree g v + deficit g v := by
    simpa only [degree,original,extra,List.length_append,List.length_map,List.length_range] using degreeCount
  have le := degree_le_input g v
  rw [size]
  unfold deficit target
  omega

private theorem flip_unique {a b : Bool} (off : a ≠ b) : b = !a := by cases a <;> cases b <;> simp_all

private theorem indexOfPort {d j : Nat} (positive : 0 < d) :
    j ∈ (List.range (d-1)).map (· + 1) ↔ j < d ∧ j ≠ 0 := by
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · rintro ⟨hj,nz⟩
    exact ⟨j-1,by omega,by omega⟩

theorem chamber_degree {g : Graph} {r : List Nat} {v k j : Nat} (hv : v ∈ r)
    (hk : k < deficit g v) (b : Bool) (hj : j < target g) :
    degree (build g r) (name (chamber v k b j)) = target g := by
  let d := target g
  let indices := if j = 0 then (List.range (d-1)).map (· + 1) else List.range d
  let part := indices.map (fun p => name (chamber v k (!b) p))
  let port := if j = 0 then [name (root v b)] else []
  have positive : 0 < d := by simp [d,target]
  have source := chamber_live hv hk b hj
  have choices {p : Nat} : p ∈ indices ↔ p < d ∧ (j ≠ 0 ∨ p ≠ 0) := by
    by_cases atPort : j = 0
    · simp [indices,atPort,indexOfPort positive]
    · simp [indices,atPort]
  have port_form {x : Nat} : x ∈ port ↔ j = 0 ∧ x = name (root v b) := by
    by_cases atPort : j = 0 <;> simp [port,atPort]
  have unique : (part ++ port).Nodup := by
    have inds : indices.Nodup := by
      by_cases atPort : j = 0
      · simpa only [indices,ite_eq_left atPort] using List.nodup_range.map (fun _ _ same => Nat.add_right_cancel same :
          Function.Injective fun u : Nat => u + 1)
      · simpa only [indices,ite_eq_right atPort] using (List.nodup_range : (List.range d).Nodup)
    refine List.nodup_append.mpr ⟨inds.map (distinct_chamber_index v k (!b)),?_,?_⟩
    · by_cases atPort : j = 0 <;> simp [port,atPort]
    · intro a ha e he same
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,rfl⟩ := port_form.mp he
      exact (by decide : (2 : Nat) ≠ 0) (congrArg tag (name_injective same))
  have same (x : Nat) : x ∈ neighbours (build g r) (name (chamber v k b j)) ↔ x ∈ part ++ port := by
    constructor
    · intro hit
      obtain ⟨live,adj⟩ := mem_neighbours.mp hit
      obtain ⟨s,hs,rfl⟩ := built_live.mp live
      have edge := (joined_exact source hs).mp adj
      rcases live_cases.mp hs with ⟨w,hw,i,rfl⟩ | ⟨w,hw,l,hl,i,p,hp,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,i,p,hp,rfl⟩
      · obtain ⟨rfl,rfl,atPort⟩ := root_chamber.mp ((joined_symm ..).trans edge)
        exact List.mem_append_right part (port_form.mpr ⟨atPort,rfl⟩)
      · obtain ⟨rfl,rfl,off,nz⟩ := chamber_chamber.mp edge
        have flip := flip_unique off
        exact List.mem_append_left port (List.mem_map.mpr ⟨p,choices.mpr ⟨hp,nz⟩,by rw [flip]⟩)
      · have h := (joined_symm ..).trans edge
        rw [outer_chamber] at h
        contradiction
      · rw [chamber_ballast] at edge
        contradiction
    · intro occurs
      rcases List.mem_append.mp occurs with middle | attach
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp middle
        obtain ⟨below,nz⟩ := choices.mp hp
        have other : b ≠ !b := by cases b <;> decide
        exact edge_live source (chamber_live hv hk (!b) below) (chamber_chamber.mpr ⟨rfl,rfl,other,nz⟩)
      · obtain ⟨atPort,rfl⟩ := port_form.mp attach
        exact edge_live source (root_live hv b) ((joined_symm ..).trans (root_chamber.mpr ⟨rfl,rfl,atPort⟩))
  have degreeCount : degree (build g r) (name (chamber v k b j)) = (part ++ port).length :=
    mass_of_same (neighbours_unique _ _) unique same
  rw [degreeCount]
  by_cases atPort : j = 0
  · simp [part,port,indices,atPort]
    omega
  · simp [part,port,indices,atPort,d]

theorem outer_degree {g : Graph} {r : List Nat} {v : Nat} (hv : v ∈ g.1) (out : v ∉ r) :
    target g < degree (build g r) (name (outer v)) := by
  let pad := (List.range (target g+1)).map (fun j => name (ballast v false j))
  have unique : pad.Nodup := List.nodup_range.map (distinct_ballast_index v false)
  have subset : pad ⊆ neighbours (build g r) (name (outer v)) := by
    intro s h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact edge_live (outer_live hv out) (ballast_live hv out false (List.mem_range.mp hj))
      (outer_ballast.mpr ⟨rfl,rfl⟩)
  have bound : target g+1 ≤ degree (build g r) (name (outer v)) := by
    simpa only [degree,pad,List.length_map,List.length_range] using unique.length_le_of_subset subset
  omega

theorem ballast_degree {g : Graph} {r : List Nat} {v j : Nat} (hv : v ∈ g.1) (out : v ∉ r)
    (b : Bool) (hj : j < target g+1) : target g < degree (build g r) (name (ballast v b j)) := by
  let pad := (List.range (target g+1)).map (fun i => name (ballast v (!b) i))
  have unique : pad.Nodup := List.nodup_range.map (distinct_ballast_index v (!b))
  have subset : pad ⊆ neighbours (build g r) (name (ballast v b j)) := by
    intro s h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact edge_live (ballast_live hv out b hj) (ballast_live hv out (!b) (List.mem_range.mp hi))
      (ballast_ballast.mpr ⟨rfl,by cases b <;> decide⟩)
  have bound : target g+1 ≤ degree (build g r) (name (ballast v b j)) := by
    simpa only [degree,pad,List.length_map,List.length_range] using unique.length_le_of_subset subset
  omega

theorem internal_degree {g : Graph} {r : List Nat} (contained : r ⊆ g.1) {a : Site}
    (internal : a ∈ internalSites g r) : degree (build g r) (name a) = target g := by
  rcases mem_internal.mp internal with ⟨v,hv,b,rfl⟩ | ⟨v,hv,k,hk,b,j,hj,rfl⟩
  · exact root_degree contained hv b
  · exact chamber_degree hv hk b hj

theorem external_degree {g : Graph} {r : List Nat} {a : Site} (external : a ∈ externalSites g r) :
    target g < degree (build g r) (name a) := by
  rcases mem_external.mp external with ⟨v,hv,out,rfl⟩ | ⟨v,hv,out,b,j,hj,rfl⟩
  · exact outer_degree hv out
  · exact ballast_degree hv out b hj

theorem minimum_region {g : Graph} {r : List Nat} {v x : Nat} (contained : r ⊆ g.1) (seed : v ∈ r) :
    x ∈ minimum (build g r) ↔ x ∈ region g r := by
  have rootLeast := root_degree contained seed false
  constructor
  · intro used
    obtain ⟨live,least⟩ := mem_minimum.mp used
    obtain ⟨a,ha,rfl⟩ := built_live.mp live
    rcases List.mem_append.mp ha with inner | ext
    · exact List.mem_map_of_mem inner
    · have more := external_degree ext
      have le := least _ (built_live.mpr ⟨_,root_live seed false,rfl⟩)
      omega
  · intro used
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
    refine mem_minimum.mpr ⟨built_live.mpr ⟨a,List.mem_append_left _ ha,rfl⟩,?_⟩
    intro y live
    obtain ⟨b,hb,rfl⟩ := built_live.mp live
    rw [internal_degree contained ha]
    exact (List.mem_append.mp hb).elim (fun inside => (internal_degree contained inside).ge)
      (fun outside => (external_degree outside).le)

end CanonicalResidual.ColourApexFold.CrownSideRegularize
