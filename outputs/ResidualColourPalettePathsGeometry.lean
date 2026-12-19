import ResidualColourPalettePathsDiscovery

namespace CanonicalResidual.ColourApexFold.PalettePaths

open CrownSideThreshold (Site SiteEdge wrapped graphSites graphEdges cellSites interiorSites anchorSites stemSites shell
  pathEdges crossEdge first last rule_colours adjacent_sites edge_cases interior_site_cases anchor_sites_iff stem_sites_iff
  shell_live shell_stem_anchor shell_anchor_ne)
open CrownSideThreshold.Site
open CrownSideThreshold renaming name -> siteName
open CrownRecovery (degree neighbours mem_neighbours neighbours_unique)

abbrev Rule := CrownSideThreshold.Rule

set_option maxHeartbeats 1200000

theorem anchor_live (g : Graph) (c : Hue) : siteName (anchor c) ∈ (wrapped g).1 :=
  List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ (anchor_sites_iff.mpr trivial)))

theorem stem_live (g : Graph) (c : Hue) : siteName (stem c) ∈ (wrapped g).1 :=
  List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ (stem_sites_iff.mpr trivial)))

theorem site_live {g : Graph} {v : Nat} (hv : v ∈ g.1) {x : Site} (hx : x ∈ cellSites v) :
    siteName x ∈ (wrapped g).1 := List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,hx⟩))

theorem left_live {g : Graph} {v : Nat} (hv : v ∈ g.1) : siteName (left v) ∈ (wrapped g).1 :=
  site_live hv (CrownSideThreshold.cell_site_cases.mpr (.inl rfl))

theorem right_live {g : Graph} {v : Nat} (hv : v ∈ g.1) : siteName (right v) ∈ (wrapped g).1 :=
  site_live hv (CrownSideThreshold.cell_site_cases.mpr (.inr (.inl rfl)))

theorem middleR_live {g : Graph} {v : Nat} (hv : v ∈ g.1) (i : Rule) : siteName (middleR v i) ∈ (wrapped g).1 :=
  site_live hv (CrownSideThreshold.cell_site_cases.mpr (.inr (.inr ⟨i,.inl rfl⟩)))

theorem middleL_live {g : Graph} {v : Nat} (hv : v ∈ g.1) (i : Rule) : siteName (middleL v i) ∈ (wrapped g).1 :=
  site_live hv (CrownSideThreshold.cell_site_cases.mpr (.inr (.inr ⟨i,.inr rfl⟩)))

theorem live_sites {g : Graph} {x : Nat} : x ∈ (wrapped g).1 ↔
    (∃ c : Hue,x = siteName (anchor c)) ∨ (∃ c : Hue,x = siteName (stem c)) ∨
    ∃ v ∈ g.1,x = siteName (left v) ∨ x = siteName (right v) ∨
      ∃ i : Rule,x = siteName (middleR v i) ∨ x = siteName (middleL v i) := by
  constructor
  · intro live
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp live
    rcases List.mem_append.mp hs with outside | inside
    · rcases List.mem_append.mp outside with ha | hb
      · have tag := anchor_sites_iff.mp ha
        cases s with
        | anchor c => exact .inl ⟨c,rfl⟩
        | _ => exact tag.elim
      · have tag := stem_sites_iff.mp hb
        cases s with
        | stem c => exact .inr (.inl ⟨c,rfl⟩)
        | _ => exact tag.elim
    · obtain ⟨v,hv,rfl | rfl | ⟨i,rfl | rfl⟩⟩ := interior_site_cases.mp inside
      · exact .inr (.inr ⟨v,hv,.inl rfl⟩)
      · exact .inr (.inr ⟨v,hv,.inr (.inl rfl)⟩)
      · exact .inr (.inr ⟨v,hv,.inr (.inr ⟨i,.inl rfl⟩)⟩)
      · exact .inr (.inr ⟨v,hv,.inr (.inr ⟨i,.inr rfl⟩)⟩)
  · rintro (⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨v,hv,rfl | rfl | ⟨i,rfl | rfl⟩⟩)
    · exact anchor_live _ c
    · exact stem_live _ c
    · exact left_live hv
    · exact right_live hv
    · exact middleR_live hv i
    · exact middleL_live hv i

theorem anchor_adjacency {g : Graph} {c : Hue} {y : Site} : adjacent (wrapped g) (siteName (anchor c)) (siteName y) = true ↔
    ∃ d : Hue,c ≠ d ∧ (y = anchor d ∨ y = stem d) := by
  rw [adjacent_sites]
  have directed {a b : Site} (hit : (a,b) ∈ graphEdges g) (one : a = anchor c ∨ b = anchor c) : (a,b) ∈ shell := by
    rcases edge_cases.mp hit with known | ⟨v,_,i,pat⟩ | ⟨⟨u,v⟩,_,same⟩
    · exact known
    · rcases one with rfl | rfl <;> simp [pathEdges] at pat
    · have pair : left u = a ∧ right v = b := by simpa [crossEdge] using same
      obtain ⟨rfl,rfl⟩ := pair
      simp at one
  constructor
  · rintro (forward | reverse)
    · have local_ := directed forward (.inl rfl)
      have which := List.mem_append.mp (shell_live local_).2
      rcases which with a | s
      · have yes := anchor_sites_iff.mp a
        cases y with
        | anchor d =>
          by_cases same : c = d
          · subst d
            exact False.elim ((show (anchor c,anchor c) ∉ shell from by fin_cases c <;> decide) local_)
          · exact ⟨d,same,.inl rfl⟩
        | _ => exact yes.elim
      · have yes := stem_sites_iff.mp s
        cases y with
        | stem d => simp [shell] at local_
        | _ => exact yes.elim
    · have local_ := directed reverse (.inr rfl)
      rcases List.mem_append.mp (shell_live local_).1 with a | s
      · have yes := anchor_sites_iff.mp a
        cases y with
        | anchor d =>
          by_cases same : c = d
          · subst d
            exact False.elim ((show (anchor c,anchor c) ∉ shell from by fin_cases c <;> decide) local_)
          · exact ⟨d,same,.inl rfl⟩
        | _ => exact yes.elim
      · have yes := stem_sites_iff.mp s
        cases y with
        | stem d => exact ⟨d,(shell_stem_anchor.mp local_).symm,.inr rfl⟩
        | _ => exact yes.elim
  · rintro ⟨d,apart,rfl | rfl⟩
    · exact (shell_anchor_ne apart).imp (fun e => edge_cases.mpr (.inl e)) (fun e => edge_cases.mpr (.inl e))
    · exact .inr (edge_cases.mpr (.inl (shell_stem_anchor.mpr apart.symm)))

theorem stem_regular {g : Graph} {v : Nat} {c : Hue} :
    adjacent (wrapped g) (siteName (stem c)) (siteName (left v)) = false ∧
    adjacent (wrapped g) (siteName (stem c)) (siteName (right v)) = false := by
  have none {e : SiteEdge} (ends : e = (stem c,left v) ∨ e = (left v,stem c) ∨
      e = (stem c,right v) ∨ e = (right v,stem c)) (used : e ∈ graphEdges g) : False := by
    rcases edge_cases.mp used with fixed | ⟨u,_,i,pat⟩ | ⟨⟨u,w⟩,_,same⟩
    · rcases ends with rfl | rfl | rfl | rfl <;> simp [shell] at fixed
    · rcases ends with rfl | rfl | rfl | rfl <;> simp [pathEdges] at pat
    · rcases ends with rfl | rfl | rfl | rfl <;> simp [crossEdge] at same
  exact ⟨Bool.eq_false_iff.mpr (fun h => (adjacent_sites.mp h).elim (none (.inl rfl)) (none (.inr (.inl rfl)))),
    Bool.eq_false_iff.mpr (fun h => (adjacent_sites.mp h).elim (none (.inr (.inr (.inl rfl)))) (none (.inr (.inr (.inr rfl)))))⟩

theorem path_edge {g : Graph} {v : Nat} (hv : v ∈ g.1) {i : Rule} {a b : Site}
    (used : (a,b) ∈ pathEdges v i) : adjacent (wrapped g) (siteName a) (siteName b) = true :=
  adjacent_sites.mpr (.inl (edge_cases.mpr (.inr (.inl ⟨v,hv,i,used⟩))))

theorem middleR_adj {g : Graph} {v : Nat} (hv : v ∈ g.1) {i : Rule} {x : Site} :
    adjacent (wrapped g) (siteName (middleR v i)) (siteName x) = true ↔
      x = left v ∨ x = middleL v i ∨ x = stem (last i) := by
  constructor
  · rw [adjacent_sites]
    rintro (edge | back)
    · rcases edge_cases.mp edge with fixed | ⟨w,hw,j,hit⟩ | ⟨⟨a,b⟩,_,eq⟩
      · simp [shell] at fixed
      · simp [pathEdges] at hit
        rcases hit with ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩ <;> simp
      · simp [crossEdge] at eq
    · rcases edge_cases.mp back with fixed | ⟨w,hw,j,hit⟩ | ⟨⟨a,b⟩,_,eq⟩
      · simp [shell] at fixed
      · simp [pathEdges] at hit
        obtain ⟨rfl,⟨rfl,rfl⟩⟩ := hit
        exact .inl rfl
      · simp [crossEdge] at eq
  · rintro (rfl | rfl | rfl)
    · exact (adjacent_symm ..).trans (path_edge hv (i := i) (by simp [pathEdges]))
    · exact path_edge hv (i := i) (by simp [pathEdges])
    · exact path_edge hv (i := i) (by simp [pathEdges])

theorem middleL_adj {g : Graph} {v : Nat} (hv : v ∈ g.1) {i : Rule} {x : Site} :
    adjacent (wrapped g) (siteName (middleL v i)) (siteName x) = true ↔
      x = right v ∨ x = middleR v i ∨ x = stem (first i) := by
  constructor
  · rw [adjacent_sites]
    rintro (edge | back)
    · rcases edge_cases.mp edge with fixed | ⟨w,hw,j,hit⟩ | ⟨⟨a,b⟩,_,eq⟩
      · simp [shell] at fixed
      · simp [pathEdges] at hit
        rcases hit with ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩ <;> simp
      · simp [crossEdge] at eq
    · rcases edge_cases.mp back with fixed | ⟨w,hw,j,hit⟩ | ⟨⟨a,b⟩,_,eq⟩
      · simp [shell] at fixed
      · simp [pathEdges] at hit
        obtain ⟨rfl,⟨rfl,rfl⟩⟩ := hit
        exact .inr (.inl rfl)
      · simp [crossEdge] at eq
  · rintro (rfl | rfl | rfl)
    · exact path_edge hv (i := i) (by simp [pathEdges])
    · exact (adjacent_symm ..).trans (path_edge hv (i := i) (by simp [pathEdges]))
    · exact path_edge hv (i := i) (by simp [pathEdges])

private theorem degree_exact_names {h : Graph} {u : Nat} {ns : List Nat} (unique : ns.Nodup)
    (same : ∀ x,x ∈ neighbours h u ↔ x ∈ ns) : degree h u = ns.length :=
  Nat.le_antisymm ((neighbours_unique h u).length_le_of_subset fun x => (same x).mp)
    (unique.length_le_of_subset fun x => (same x).mpr)

theorem middleR_degree {g : Graph} {v : Nat} (hv : v ∈ g.1) (i : Rule) :
    degree (wrapped g) (siteName (middleR v i)) = 3 := by
  let ns := [left v,middleL v i,stem (last i)]
  have unique : ns.Nodup := by simp [ns]
  have same (x : Nat) : x ∈ neighbours (wrapped g) (siteName (middleR v i)) ↔ x ∈ ns.map siteName := by
    constructor
    · intro hit
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp (mem_neighbours.mp hit).1
      have form := (middleR_adj hv).mp (mem_neighbours.mp hit).2
      exact List.mem_map_of_mem (by simpa [ns] using form)
    · intro hit
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hit
      have form : s = left v ∨ s = middleL v i ∨ s = stem (last i) := by simpa [ns] using hs
      refine mem_neighbours.mpr ⟨?_,(middleR_adj hv).mpr form⟩
      rcases form with rfl | rfl | rfl
      · exact left_live hv
      · exact middleL_live hv i
      · exact stem_live _ _
  exact degree_exact_names (unique.map CrownSideThreshold.name_injective) same

theorem middleL_degree {g : Graph} {v : Nat} (hv : v ∈ g.1) (i : Rule) :
    degree (wrapped g) (siteName (middleL v i)) = 3 := by
  let ns := [right v,middleR v i,stem (first i)]
  have unique : ns.Nodup := by simp [ns]
  have same (x : Nat) : x ∈ neighbours (wrapped g) (siteName (middleL v i)) ↔ x ∈ ns.map siteName := by
    constructor
    · intro hit
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp (mem_neighbours.mp hit).1
      have form := (middleL_adj hv).mp (mem_neighbours.mp hit).2
      exact List.mem_map_of_mem (by simpa [ns] using form)
    · intro hit
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hit
      have form : s = right v ∨ s = middleR v i ∨ s = stem (first i) := by simpa [ns] using hs
      refine mem_neighbours.mpr ⟨?_,(middleL_adj hv).mpr form⟩
      rcases form with rfl | rfl | rfl
      · exact right_live hv
      · exact middleR_live hv i
      · exact stem_live _ _
  exact degree_exact_names (unique.map CrownSideThreshold.name_injective) same

theorem terminal_degrees {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    6 ≤ degree (wrapped g) (siteName (left v)) ∧ 6 ≤ degree (wrapped g) (siteName (right v)) := by
  let L := (List.finRange 6).map (fun i => siteName (middleR v i))
  let R := (List.finRange 6).map (fun i => siteName (middleL v i))
  have dL : L.Nodup := (List.nodup_finRange 6).map (fun _ _ eq => (Site.middleR.inj (CrownSideThreshold.name_injective eq)).2)
  have dR : R.Nodup := (List.nodup_finRange 6).map (fun _ _ eq => (Site.middleL.inj (CrownSideThreshold.name_injective eq)).2)
  have sL : L ⊆ neighbours (wrapped g) (siteName (left v)) := by
    intro _ h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact mem_neighbours.mpr ⟨middleR_live hv i,(adjacent_symm ..).trans ((middleR_adj hv).mpr (.inl rfl))⟩
  have sR : R ⊆ neighbours (wrapped g) (siteName (right v)) := by
    intro _ h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact mem_neighbours.mpr ⟨middleL_live hv i,(adjacent_symm ..).trans ((middleL_adj hv).mpr (.inl rfl))⟩
  exact ⟨dL.length_le_of_subset sL,dR.length_le_of_subset sR⟩

private def anchorNeighbors (c : Hue) : List Site :=
  ((List.finRange 3).filter (fun d => d != c)).flatMap fun d => [anchor d,stem d]

private theorem anchor_neighbors_iff {c : Hue} {x : Site} : x ∈ anchorNeighbors c ↔ ∃ d : Hue,c ≠ d ∧ (x = anchor d ∨ x = stem d) := by
  simp only [anchorNeighbors,List.mem_flatMap,List.mem_filter,List.mem_finRange,true_and,bne_iff_ne,List.mem_pair]
  exact exists_congr (fun _ => and_congr_left' ⟨Ne.symm,Ne.symm⟩)

theorem anchor_degree (g : Graph) (c : Hue) : degree (wrapped g) (siteName (anchor c)) = 4 := by
  have unique : (anchorNeighbors c).Nodup := by fin_cases c <;> decide
  have four : (anchorNeighbors c).length = 4 := by fin_cases c <;> decide
  have same (x : Nat) : x ∈ neighbours (wrapped g) (siteName (anchor c)) ↔ x ∈ (anchorNeighbors c).map siteName := by
    constructor
    · intro hit
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp (mem_neighbours.mp hit).1
      exact List.mem_map_of_mem (anchor_neighbors_iff.mpr (anchor_adjacency.mp (mem_neighbours.mp hit).2))
    · intro hit
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hit
      have form := anchor_neighbors_iff.mp hs
      refine mem_neighbours.mpr ⟨?_,anchor_adjacency.mpr form⟩
      obtain ⟨d,_,rfl | rfl⟩ := form
      · exact anchor_live _ d
      · exact stem_live _ d
  have length := degree_exact_names (unique.map CrownSideThreshold.name_injective) same
  simpa only [List.length_map,four] using length

private def stemWitnesses (v : Nat) (c : Hue) : List Site :=
  (((List.finRange 3).filter fun d => d != c).map anchor) ++
    (((List.finRange 6).filter fun i => last i == c).map (middleR v)) ++
    (((List.finRange 6).filter fun i => first i == c).map (middleL v))

theorem stem_degree_lower {g : Graph} {v : Nat} (hv : v ∈ g.1) (c : Hue) :
    6 ≤ degree (wrapped g) (siteName (stem c)) := by
  let witness := (stemWitnesses v c).map siteName
  have unique (w : Nat) (h : Hue) : (stemWitnesses w h).Nodup := by
    fin_cases h <;> simp [stemWitnesses,first,last,List.finRange_succ,List.nodup_cons]
  have six : witness.length = 6 := by fin_cases c <;> rfl
  have sub : witness ⊆ neighbours (wrapped g) (siteName (stem c)) := by
    intro x hit
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hit
    simp only [stemWitnesses,List.mem_append,List.mem_map,List.mem_filter,List.mem_finRange,true_and,bne_iff_ne,beq_iff_eq] at hs
    rcases hs with (⟨d,off,rfl⟩ | ⟨i,rfl,rfl⟩) | ⟨i,rfl,rfl⟩
    · exact mem_neighbours.mpr ⟨anchor_live _ d,(adjacent_symm ..).trans (anchor_adjacency.mpr ⟨c,off,.inr rfl⟩)⟩
    · exact mem_neighbours.mpr ⟨middleR_live hv _,(adjacent_symm ..).trans ((middleR_adj hv).mpr (.inr (.inr rfl)))⟩
    · exact mem_neighbours.mpr ⟨middleL_live hv _,(adjacent_symm ..).trans ((middleL_adj hv).mpr (.inr (.inr rfl)))⟩
  have le : witness.length ≤ degree (wrapped g) (siteName (stem c)) :=
    ((unique v c).map CrownSideThreshold.name_injective).length_le_of_subset sub
  rwa [six] at le

theorem anchors_are_raw {g : Graph} {v x : Nat} (hv : v ∈ g.1) :
    x ∈ anchors (wrapped g) ↔ ∃ c : Hue,x = siteName (anchor c) := by
  simp only [anchors,List.mem_filter,List.mem_dedup,beq_iff_eq]
  constructor
  · rintro ⟨live,four⟩
    rcases live_sites.mp live with ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨w,hw,rfl | rfl | ⟨i,rfl | rfl⟩⟩
    · exact ⟨c,rfl⟩
    · have low := stem_degree_lower hv c
      omega
    · have low := (terminal_degrees hw).1
      omega
    · have low := (terminal_degrees hw).2
      omega
    · rw [middleR_degree hw] at four
      contradiction
    · rw [middleL_degree hw] at four
      contradiction
  · rintro ⟨c,rfl⟩
    exact ⟨anchor_live g c,anchor_degree g c⟩

end CanonicalResidual.ColourApexFold.PalettePaths
