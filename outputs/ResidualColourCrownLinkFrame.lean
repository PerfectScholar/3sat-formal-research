import ResidualColourCrownRecoveryDegree

namespace CanonicalResidual.ColourApexFold.CrownLinkFrame

open CrownFrame (frame roots stem tip vertex_form tip_live stem_live center_live)
open CrownLift (WithoutIsolates DistinctNeighbourhoods)
open CrownRecovery (neighbours degree mem_neighbours neighbours_unique)
open WideRelativeCompletion.PairCompatibility.ObservedColour (VertexWalk VertexConnected)

set_option maxHeartbeats 550000

/-- Close the two reserved arms into a five-cycle, using one extra edge. -/
def linked (g : Graph) : Graph := ((frame g).1,(tip 0,tip 1) :: (frame g).2)

theorem linked_adjacency {g : Graph} {u v : Nat} :
    adjacent (linked g) u v = true ↔ adjacent (frame g) u v = true ∨
      (u = tip 0 ∧ v = tip 1) ∨ (u = tip 1 ∧ v = tip 0) := by
  simp only [adjacent_iff,linked,List.mem_cons,Prod.mk.injEq]
  tauto

theorem original_adjacency {g : Graph} {u v : Nat} (h : adjacent (frame g) u v = true) :
    adjacent (linked g) u v = true := linked_adjacency.mpr (Or.inl h)

private theorem first_root (g : Graph) : 0 ∈ roots g := List.mem_cons_self
private theorem second_root (g : Graph) : 1 ∈ roots g := List.mem_cons_of_mem _ List.mem_cons_self

private theorem no_tip_zero (r : Nat) : tip r ≠ 0 := by unfold tip; omega
private theorem stem_not_tip (r s : Nat) : stem r ≠ tip s := by unfold stem tip; omega
private theorem tip_not_stem (r s : Nat) : tip r ≠ stem s := (stem_not_tip s r).symm
private theorem same_tip {r s : Nat} : tip r = tip s ↔ r = s := by unfold tip; omega

attribute [local simp] no_tip_zero stem_not_tip tip_not_stem same_tip

theorem center_neighbours {g : Graph} {x : Nat} :
    adjacent (linked g) 0 x = true ↔ ∃ r ∈ roots g,x = stem r := by
  rw [linked_adjacency,CrownFrame.center_adjacent]
  simp [tip]

theorem stem_neighbours {g : Graph} {r x : Nat} :
    adjacent (linked g) (stem r) x = true ↔ r ∈ roots g ∧ (x = 0 ∨ x = tip r) := by
  rw [linked_adjacency,CrownFrame.stem_adjacent]
  simp

private theorem dummy_original_neighbour {g : Graph} {r x : Nat} (dummy : r < 2) (live : x ∈ (frame g).1) :
    adjacent (frame g) (tip r) x = true → x = stem r := by
  intro edge
  rcases vertex_form.mp live with rfl | ⟨s,hs,rfl | rfl⟩
  · obtain ⟨w,_,eq⟩ := CrownFrame.center_adjacent.mp ((adjacent_symm ..).trans edge)
    exact (tip_not_stem r w eq).elim
  · have eq := (CrownFrame.stem_tip_adjacent.mp ((adjacent_symm ..).trans edge)).1
    rw [eq]
  · obtain ⟨u,v,eq,_,_⟩ := CrownFrame.tips_adjacent.mp edge
    omega

theorem first_tip_neighbours {g : Graph} {x : Nat} (live : x ∈ (linked g).1) :
    adjacent (linked g) (tip 0) x = true ↔ x = stem 0 ∨ x = tip 1 := by
  constructor
  · intro h
    rcases linked_adjacency.mp h with old | ⟨_,rfl⟩ | ⟨bad,_⟩
    · exact .inl (dummy_original_neighbour (by decide) live old)
    · exact .inr rfl
    · have impossible := same_tip.mp bad
      omega
  · rintro (rfl | rfl)
    · exact original_adjacency ((adjacent_symm ..).trans (CrownFrame.stem_edge (first_root g)))
    · exact linked_adjacency.mpr (.inr (.inl ⟨rfl,rfl⟩))

theorem second_tip_neighbours {g : Graph} {x : Nat} (live : x ∈ (linked g).1) :
    adjacent (linked g) (tip 1) x = true ↔ x = stem 1 ∨ x = tip 0 := by
  constructor
  · intro h
    rcases linked_adjacency.mp h with old | ⟨bad,_⟩ | ⟨_,rfl⟩
    · exact .inl (dummy_original_neighbour (by decide) live old)
    · have impossible := same_tip.mp bad
      omega
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact original_adjacency ((adjacent_symm ..).trans (CrownFrame.stem_edge (second_root g)))
    · exact linked_adjacency.mpr (.inr (.inr ⟨rfl,rfl⟩))

theorem linked_scoped {g : Graph} (safe : PairQuotient.ScopedEdges g) :
    PairQuotient.ScopedEdges (linked g) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | old
  · exact ⟨tip_live (first_root g),tip_live (second_root g)⟩
  · exact CrownFrame.frame_scoped safe _ old

theorem linked_incident (g : Graph) : WithoutIsolates (linked g) := by
  intro v live
  obtain ⟨w,hw,h⟩ := CrownFrame.frame_without_isolates g v live
  exact ⟨w,hw,original_adjacency h⟩

theorem linked_connected (g : Graph) : VertexConnected (linked g) := by
  have transport {u v : Nat} (old : VertexWalk (frame g) u v) : VertexWalk (linked g) u v := by
    induction old with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail (original_adjacency edge)
  exact fun u hu v hv => transport (CrownFrame.frame_connected g u hu v hv)

private theorem linked_stem_tip {g : Graph} {r s : Nat} :
    adjacent (linked g) (stem r) (tip s) = true ↔ r = s ∧ r ∈ roots g := by
  rw [linked_adjacency,CrownFrame.stem_tip_adjacent]
  simp

theorem linked_distinct (g : Graph) : DistinctNeighbourhoods (linked g) := by
  have centerStem {r : Nat} (hr : r ∈ roots g)
      (same : ∀ w ∈ (linked g).1,adjacent (linked g) 0 w = adjacent (linked g) (stem r) w) : False := by
    have edge := (same 0 (center_live g)).trans (stem_neighbours.mpr ⟨hr,.inl rfl⟩)
    obtain ⟨s,_,eq⟩ := center_neighbours.mp edge
    unfold stem at eq
    omega
  have centerTip {r : Nat}
      (same : ∀ w ∈ (linked g).1,adjacent (linked g) 0 w = adjacent (linked g) (tip r) w) : False := by
    obtain ⟨s,hs,off⟩ : ∃ s ∈ roots g,s ≠ r := by
      by_cases isZero : r = 0
      · exact ⟨1,second_root g,by omega⟩
      · exact ⟨0,first_root g,fun eq => isZero eq.symm⟩
    have edge := (same (stem s) (stem_live hs)).symm.trans (center_neighbours.mpr ⟨s,hs,rfl⟩)
    exact off ((linked_stem_tip.mp ((adjacent_symm ..).trans edge)).1)
  have stemTip {r s : Nat} (hr : r ∈ roots g)
      (same : ∀ w ∈ (linked g).1,adjacent (linked g) (stem r) w = adjacent (linked g) (tip s) w) : False := by
    have edge := (same 0 (center_live g)).symm.trans (stem_neighbours.mpr ⟨hr,.inl rfl⟩)
    obtain ⟨w,_,eq⟩ := center_neighbours.mp (show adjacent (linked g) 0 (tip s) = true from (adjacent_symm ..).trans edge)
    exact tip_not_stem s w eq
  intro u hu v hv same
  obtain rfl | ⟨r,hr,rfl | rfl⟩ := vertex_form.mp hu <;>
    obtain rfl | ⟨s,hs,rfl | rfl⟩ := vertex_form.mp hv
  · rfl
  · exact (centerStem hs same).elim
  · exact (centerTip same).elim
  · exact (centerStem hr (fun w hw => (same w hw).symm)).elim
  · have edge := (same _ (tip_live hr)).symm.trans (linked_stem_tip.mpr ⟨rfl,hr⟩)
    exact congrArg stem ((linked_stem_tip.mp edge).1.symm)
  · exact (stemTip hr same).elim
  · exact (centerTip (fun w hw => (same w hw).symm)).elim
  · exact (stemTip hs (fun w hw => (same w hw).symm)).elim
  · have edge := (same _ (stem_live hr)).symm.trans ((adjacent_symm ..).trans (linked_stem_tip.mpr ⟨rfl,hr⟩))
    exact congrArg tip ((linked_stem_tip.mp ((adjacent_symm ..).trans edge)).1)

private theorem frame_edge_form {g : Graph} {e : Edge} :
    e ∈ (frame g).2 ↔ (∃ r ∈ roots g,e = (0,stem r) ∨ e = (stem r,tip r)) ∨
      ∃ uv ∈ g.2,e = CrownFrame.original uv := by
  simp only [frame,List.mem_append,List.mem_flatMap,List.mem_dedup,CrownFrame.links,List.mem_cons,
    List.not_mem_nil,or_false,List.mem_map,eq_comm]

private theorem palette (c : Fin 3) : c ≠ c+2 ∧ c+2 ≠ c ∧ c+2 ≠ c+1 ∧ c ≠ c+1 := by
  fin_cases c <;> decide

theorem linked_exact {g : Graph} (scope : PairQuotient.ScopedEdges g) :
    Colourable (linked g) 3 ↔ Colourable g 3 := by
  refine Iff.trans ?_ (CrownFrame.frame_exact scope)
  constructor
  · rintro ⟨paint,proper⟩
    exact ⟨paint,fun u hu v hv edge => proper u hu v hv (original_adjacency edge)⟩
  · rintro ⟨paint,proper⟩
    let c := paint 0
    let a (v : Nat) : Fin 3 :=
      if v = stem 0 ∨ v = stem 1 then c+2 else if v = tip 0 then c else if v = tip 1 then c+1 else paint v
    have atCenter : a 0 = c := by simp [a,stem,tip,c]
    have firstStem : a (stem 0) = c+2 := by simp [a]
    have secondStem : a (stem 1) = c+2 := by simp [a]
    have firstTip : a (tip 0) = c := by simp [a]
    have secondTip : a (tip 1) = c+1 := by simp [a]
    have otherStem (r : Nat) (hr : 2 ≤ r) : a (stem r) = paint (stem r) := by
      have p : stem r ≠ stem 0 := by unfold stem; omega
      have q : stem r ≠ stem 1 := by unfold stem; omega
      simp [a,p,q]
    have otherTip (r : Nat) (hr : 2 ≤ r) : a (tip r) = paint (tip r) := by
      have a0 : r ≠ 0 := by omega
      have a1 : r ≠ 1 := by omega
      simp [a,a0,a1]
    have forward (e : Edge) (used : e ∈ (linked g).2) : a e.1 ≠ a e.2 := by
      rcases List.mem_cons.mp used with rfl | old
      · change a (tip 0) ≠ a (tip 1)
        rw [firstTip,secondTip]
        exact (palette c).2.2.2
      · have baseline := (CrownFrame.frame_scoped scope) e old
        have fit := proper e.1 baseline.1 e.2 baseline.2 (adjacent_iff.mpr (.inl old))
        rcases frame_edge_form.mp old with ⟨r,hr,rfl | rfl⟩ | ⟨uv,hu,rfl⟩
        · change a 0 ≠ a (stem r)
          by_cases zr : r = 0
          · rw [zr,atCenter,firstStem]
            exact (palette c).1
          by_cases one : r = 1
          · rw [one,atCenter,secondStem]
            exact (palette c).1
          rw [otherStem r (by omega)]
          exact (show a 0 = paint 0 from atCenter).symm ▸ fit
        · change a (stem r) ≠ a (tip r)
          by_cases zr : r = 0
          · rw [zr,firstStem,firstTip]
            exact (palette c).2.1
          by_cases one : r = 1
          · rw [one,secondStem,secondTip]
            exact (palette c).2.2.1
          rw [otherStem r (by omega),otherTip r (by omega)]
          exact fit
        · change a (tip (uv.1+2)) ≠ a (tip (uv.2+2))
          rw [otherTip _ (by omega),otherTip _ (by omega)]
          exact fit
    exact ⟨a,fun u _ v _ edge => (adjacent_iff.mp edge).elim (fun h => forward (u,v) h)
      (fun h => (forward (v,u) h).symm)⟩

end CanonicalResidual.ColourApexFold.CrownLinkFrame
