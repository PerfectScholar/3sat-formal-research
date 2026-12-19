import ResidualProbeSharedSeedPairCoverSignedInteractionBoundarySearch

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary

open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup)

def dense (n : Nat) : List Term := (pairs (List.range n)).map fun e => (e,(0,0,0,1))

private def edge (x y : Nat) : Term := ((min x y,max x y),(0,0,0,1))

private theorem edge_dense {n x y : Nat} (hx : x < n) (hy : y < n) (different : x ≠ y) :
    edge x y ∈ dense n := by
  unfold dense
  apply List.mem_map.mpr
  refine ⟨(min x y,max x y),pairs_mem.mpr ?_,rfl⟩
  by_cases order : x ≤ y
  · simp [min_eq_left order,max_eq_right order,hx,hy,show x < y by omega]
  · have back : y ≤ x := by omega
    simp [min_eq_right back,max_eq_left back,hx,hy,show y < x by omega]

private theorem dense_live {n v : Nat} (live : v ∈ names (dense n)) : v < n := by
  obtain ⟨r,hr,whereItIs⟩ := mem_names.mp live
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  have bounds := pairs_mem.mp he
  rcases whereItIs with rfl | rfl
  · exact List.mem_range.mp bounds.1
  · exact List.mem_range.mp bounds.2.1

private theorem edge_free {n x y : Nat} {removed : List Nat}
    (hx : x < n) (hy : y < n) (xx : x ∉ removed) (yy : y ∉ removed) (different : x ≠ y) :
    edge x y ∈ Pins.freeRows (dense n) removed := by
  apply Pins.free_rows_mem.mpr
  refine ⟨edge_dense hx hy different,?_⟩
  by_cases order : x ≤ y
  · simpa [edge,min_eq_left order,max_eq_right order] using And.intro xx yy
  · have back : y ≤ x := by omega
    simpa [edge,min_eq_right back,max_eq_left back] using And.intro yy xx

private theorem region_contains_dense {n : Nat} {p : Nat × Nat} {key anchor v : Nat}
    (anchorLive : anchor < n) (vLive : v < n)
    (anchorIn : inRegion (prepare (dense n) p) key anchor = true) (vOut : v ∉ ports p) :
    inRegion (prepare (dense n) p) key v = true := by
  by_cases same : v = anchor
  · simpa [same] using anchorIn
  change (away p anchor && (lookup (prepare (dense n) p).2 anchor == key)) = true at anchorIn
  have paired : away p anchor = true ∧ lookup (prepare (dense n) p).2 anchor = key := by
    simpa using anchorIn
  have anchorOut : anchor ∉ ports p := by simpa [away] using paired.1
  have direct := edge_free vLive anchorLive vOut anchorOut same
  have labelEq : lookup (prepare (dense n) p).2 (edge v anchor).1.1 =
      lookup (prepare (dense n) p).2 (edge v anchor).1.2 :=
    Components.edge_labels (List.mem_map_of_mem (f := Prod.fst) direct)
  have connected : lookup (prepare (dense n) p).2 v = lookup (prepare (dense n) p).2 anchor := by
    by_cases order : v ≤ anchor
    · simpa [edge,min_eq_left order,max_eq_right order] using labelEq
    · have back : anchor ≤ v := by omega
      simpa [edge,min_eq_right back,max_eq_left back] using labelEq.symm
  change (away p v && (lookup (prepare (dense n) p).2 v == key)) = true
  rw [connected,paired.2]
  simp [away,vOut]

private theorem compatible_edge_diff {x y : Nat} {rows : List Term} {flip : Assignment}
    (hx : x ≠ y) (used : edge x y ∈ rows) (good : Compatible rows flip) : flip x ≠ flip y := by
  intro equal
  have h := good (edge x y) used
  by_cases order : x ≤ y
  · have sub : Submodular (retable (0,0,0,1) (flip x) (flip y)) := by
      rcases h with same | sub
      · have eq : x = y := by simpa [edge,min_eq_left order,max_eq_right order] using same
        exact (hx eq).elim
      · simpa [conditioned,edge,min_eq_left order,max_eq_right order] using sub
    have signs := (submodular_under_flip _ _ _).mp sub
    simp [equal,diagonal,offDiagonal] at signs
    exact Nat.not_succ_le_zero 0 signs
  · have back : y ≤ x := by omega
    have sub : Submodular (retable (0,0,0,1) (flip y) (flip x)) := by
      rcases h with same | sub
      · have eq : y = x := by simpa [edge,min_eq_right back,max_eq_left back] using same
        exact (hx eq.symm).elim
      · simpa [conditioned,edge,min_eq_right back,max_eq_left back] using sub
    have signs := (submodular_under_flip _ _ _).mp sub
    simp [equal,diagonal,offDiagonal] at signs
    exact Nat.not_succ_le_zero 0 signs

private theorem no_three_distinct (x y z : Bool) : x ≠ y → x ≠ z → y ≠ z → False := by
  cases x <;> cases y <;> cases z <;> decide

theorem dense_barrier_of_size {cap n : Nat} (big : cap + 5 ≤ n) : findJob cap (dense n) = none := by
  cases found : findJob cap (dense n) with
  | none => rfl
  | some job =>
    obtain ⟨p,_,key,anchor,anchorLive,anchorIn,plan,_,ready⟩ := found_shape found
    obtain ⟨finite,frame⟩ := Pins.locate_sound ready
    let excluded := (ports p ++ plan.1).toFinset
    let remaining := Finset.range n \ excluded
    have deleted : excluded.card ≤ cap + 2 := by
      have h := List.toFinset_card_le (ports p ++ plan.1)
      change excluded.card ≤ (ports p ++ plan.1).length at h
      simp only [List.length_append,ports,List.length_cons,List.length_nil] at h
      omega
    have enough : 2 < remaining.card := by
      have left := Finset.le_card_sdiff excluded (Finset.range n)
      rw [Finset.card_range] at left
      change n - excluded.card ≤ remaining.card at left
      omega
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp enough
    have live {v : Nat} (vRest : v ∈ remaining) : v < n ∧ v ∉ ports p ∧ v ∉ plan.1 := by
      simpa [remaining,excluded,List.mem_append,not_or] using vRest
    have kept {u v : Nat} (hu : u ∈ remaining) (hv : v ∈ remaining) (different : u ≠ v) :
        edge u v ∈ Pins.freeRows
          (Pins.freeRows (blocks (dense n) (inRegion (prepare (dense n) p) key)).1 (ports p))
          plan.1 := by
      obtain ⟨uLive,uOut,uNone⟩ := live hu
      obtain ⟨vLive,vOut,vNone⟩ := live hv
      have bothIn := region_contains_dense (dense_live anchorLive) uLive anchorIn uOut
      have here : edge u v ∈ (blocks (dense n) (inRegion (prepare (dense n) p) key)).1 := by
        refine List.mem_filter.mpr ⟨edge_dense uLive vLive different,?_⟩
        by_cases order : u ≤ v
        · simp [owns,edge,min_eq_left order,max_eq_right order,bothIn]
        · have back : v ≤ u := by omega
          simp [owns,edge,min_eq_right back,max_eq_left back,bothIn]
      have portsFree : edge u v ∈ Pins.freeRows
          (blocks (dense n) (inRegion (prepare (dense n) p) key)).1 (ports p) := by
        have h := (Pins.free_rows_mem.mp (edge_free uLive vLive uOut vOut different))
        exact Pins.free_rows_mem.mpr ⟨here,h.2⟩
      have missing := Pins.free_rows_mem.mp (edge_free uLive vLive uNone vNone different)
      exact Pins.free_rows_mem.mpr ⟨portsFree,missing.2⟩
    have a := compatible_edge_diff xy (kept hx hy xy) frame
    have b := compatible_edge_diff xz (kept hx hz xz) frame
    have c := compatible_edge_diff yz (kept hy hz yz) frame
    exact (no_three_distinct _ _ _ a b c).elim

theorem dense_barrier (cap : Nat) : findJob cap (dense (cap + 5)) = none :=
  dense_barrier_of_size (Nat.le_refl _)

theorem dense_requires_capacity {cap n : Nat} {job : Job} (found : findJob cap (dense n) = some job) :
    n ≤ cap + 4 := by
  by_contra tooSmall
  have empty : findJob cap (dense n) = none := dense_barrier_of_size (by omega)
  rw [found] at empty
  contradiction

theorem dense_zero (n : Nat) : within (dense n) 0 := by
  refine ⟨fun _ => false,?_⟩
  simp [score,dense,TwoPortPrices.atMask,List.map_map,Function.comp_def]

theorem dense_fixed (cap : Nat) : run cap (dense (cap + 5)) = dense (cap + 5) := by
  exact Function.iterate_fixed (show step cap (dense (cap + 5)) = _ by simp [step,dense_barrier]) _

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary
