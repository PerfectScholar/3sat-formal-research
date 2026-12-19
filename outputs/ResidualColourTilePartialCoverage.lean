import ResidualColourTilePartialScan
import ResidualColourTileScanComplete
import ResidualColourOnePortPeel

namespace CanonicalResidual.ColourApexFold.TilePartialScan

open TwoPortProjection (Enclosed interior_member)
open TwoPortProjection.Discovery (frame component mem_available mem_component component_in_enclosure)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open TilePartialBlueprint (double missingPair retained doubleCuts)

def blueprintFrame (hole : Edge) : Graph := frame (double hole,(0,22))

def seedA (hole : Edge) : Nat := (retained (missingPair hole)).headD 0

def seedB (hole : Edge) : Nat := (retained (missingPair hole)).getD 1 0

def reachableCheck (hole : Edge) : Bool :=
  let g := blueprintFrame hole
  let a := seedA hole
  let b := seedB hole
  let before := TileScan.sweepReached g a
  let after := TileScan.sweepReached g b
  (g.1.contains a && g.1.contains b) &&
    (retained (missingPair hole)).all fun v => before.contains v || after.contains v

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 40000 in
theorem two_roots_cover : doubleCuts.all reachableCheck = true := by decide +kernel

theorem all_sizes : doubleCuts.all (fun p => (retained (missingPair p)).length == 19) = true := by
  decide +kernel

theorem split_example :
    1 ∈ (blueprintFrame (2,8)).1 ∧ 3 ∈ (blueprintFrame (2,8)).1 ∧
      ¬ Merge.Walk (blueprintFrame (2,8)).2 1 3 := by
  have noIncident : (blueprintFrame (2,8)).2.all (fun e => e.1 != 1 && e.2 != 1) = true := by
    decide +kernel
  have stuck {z : Nat} (path : Merge.Walk (blueprintFrame (2,8)).2 1 z) : z = 1 := by
    induction path with
    | refl => rfl
    | tail _ arc prev =>
      rcases arc with forward | reverse
      · have read := Bool.and_eq_true_iff.mp (List.all_eq_true.mp noIncident _ forward)
        exact (bne_iff_ne.mp read.1 prev).elim
      · have read := Bool.and_eq_true_iff.mp (List.all_eq_true.mp noIncident _ reverse)
        exact (bne_iff_ne.mp read.2 prev).elim
  exact ⟨by decide +kernel,by decide +kernel,fun path => (by decide : (3 : Nat) ≠ 1) (stuck path)⟩

private theorem frame_names {hole : Edge} {v : Nat} :
    v ∈ (blueprintFrame hole).1 ↔ v ∈ retained (missingPair hole) := by
  constructor
  · intro listed
    obtain ⟨inside,offA,offB⟩ := mem_available.mp listed
    change v ∈ 0::22::retained (missingPair hole) at inside
    simpa only [List.mem_cons,offA,offB,false_or] using inside
  · intro kept
    have bound := (TilePartialBlueprint.mem_retained.mp kept).1
    exact mem_available.mpr ⟨interior_member.mpr (.inr (.inr kept)),Nat.ne_of_gt bound.1,Nat.ne_of_lt bound.2⟩

private theorem names_transport {g : Graph} {e hole : Edge} {r : List Nat} {u : Nat → Nat}
    (closed : Enclosed g e r) (shape : TileKeys.Renames (double hole) (TileMask.patch g e r) u)
    (first : u 0 = e.1) (last : u 22 = e.2) {x : Nat} (here : x ∈ (blueprintFrame hole).1) :
    u x ∈ r ∧ u x ∈ (frame (g,e)).1 := by
  obtain ⟨used,offA,offB⟩ := mem_available.mp here
  have awayA : u x ≠ e.1 := fun eq =>
    offA (shape.unique _ used _ (TilePartialBlueprint.first _) (eq.trans first.symm))
  have awayB : u x ≠ e.2 := fun eq =>
    offB (shape.unique _ used _ (TilePartialBlueprint.last _) (eq.trans last.symm))
  have target := interior_member.mp (shape.names.mem_iff.mp (List.mem_map_of_mem used))
  have inRegion := (target.resolve_left awayA).resolve_left awayB
  exact ⟨inRegion,mem_available.mpr ⟨closed.contained inRegion,awayA,awayB⟩⟩

private theorem arc_transport {g : Graph} {e hole : Edge} {r : List Nat} {u : Nat → Nat}
    (closed : Enclosed g e r) (shape : TileKeys.Renames (double hole) (TileMask.patch g e r) u)
    (first : u 0 = e.1) (last : u 22 = e.2) {x y : Nat} (arc : Merge.Arc (blueprintFrame hole).2 x y) :
    Merge.Arc (frame (g,e)).2 (u x) (u y) := by
  have endpoints : PairQuotient.ScopedEdges (blueprintFrame hole) :=
    OnePortPeel.induced_scope _ _
  have hx : x ∈ (blueprintFrame hole).1 := arc.elim (fun h => (endpoints (x,y) h).1) (fun h => (endpoints (y,x) h).2)
  have hy : y ∈ (blueprintFrame hole).1 := arc.elim (fun h => (endpoints (x,y) h).2) (fun h => (endpoints (y,x) h).1)
  have ix := names_transport closed shape first last hx
  have iy := names_transport closed shape first last hy
  have same := (induced_adjacent (g := double hole) hx hy).symm.trans (adjacent_iff.mpr arc)
  have inPatch := (shape.edges _ (mem_available.mp hx).1 _ (mem_available.mp hy).1).symm.trans same
  have eligA : u x ∈ (TileMask.patch g e r).1 := interior_member.mpr (.inr (.inr ix.1))
  have eligB : u y ∈ (TileMask.patch g e r).1 := interior_member.mpr (.inr (.inr iy.1))
  have kept := (TileMask.adjacent_mask.mp ((induced_adjacent (g := TileMask.mask g r) eligA eligB).symm.trans inPatch)).1
  exact adjacent_iff.mp ((induced_adjacent (g := g) ix.2 iy.2).trans kept)

private theorem walk_transport {g : Graph} {e hole : Edge} {r : List Nat} {u : Nat → Nat}
    (closed : Enclosed g e r) (shape : TileKeys.Renames (double hole) (TileMask.patch g e r) u)
    (first : u 0 = e.1) (last : u 22 = e.2) {x y : Nat} (path : Merge.Walk (blueprintFrame hole).2 x y) :
    Merge.Walk (frame (g,e)).2 (u x) (u y) := by
  induction path with
  | refl => exact .refl
  | tail _ arc ih => exact ih.tail (arc_transport closed shape first last arc)

private theorem combine_components {g : Graph} {e hole : Edge} {r : List Nat} {u : Nat → Nat}
    (allowed : hole ∈ doubleCuts) (closed : Enclosed g e r) (unique : r.Nodup)
    (shape : TileKeys.Renames (double hole) (TileMask.patch g e r) u)
    (first : u 0 = e.1) (last : u 22 = e.2) :
    let a := u (seedA hole)
    let b := u (seedB hole)
    a ∈ (frame (g,e)).1 ∧ b ∈ (frame (g,e)).1 ∧
      (joined (component (frame (g,e),a)) (component (frame (g,e),b))).Perm r := by
  let a := u (seedA hole)
  let b := u (seedB hole)
  let ca := component (frame (g,e),a)
  let cb := component (frame (g,e),b)
  have checked := List.all_eq_true.mp two_roots_cover hole allowed
  obtain ⟨seeds,covered⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨pa,pb⟩ := Bool.and_eq_true_iff.mp seeds
  have seedLeft := names_transport closed shape first last (List.contains_iff_mem.mp pa)
  have seedRight := names_transport closed shape first last (List.contains_iff_mem.mp pb)
  refine ⟨seedLeft.2,seedRight.2,(List.perm_ext_iff_of_nodup (List.nodup_dedup (ca++cb)) unique).mpr ?_⟩
  intro x
  simp only [List.mem_dedup,List.mem_append]
  constructor
  · exact fun h => h.elim (fun y => component_in_enclosure (q := (g,e)) closed seedLeft.1 y)
      (fun y => component_in_enclosure (q := (g,e)) closed seedRight.1 y)
  · intro inside
    have patchVertex : x ∈ (TileMask.patch g e r).1 := interior_member.mpr (.inr (.inr inside))
    obtain ⟨v,origin,moved⟩ := List.mem_map.mp (shape.names.mem_iff.mpr patchVertex)
    have offA : v ≠ 0 := fun eq => closed.primaryOutside ((moved.symm.trans (eq ▸ first)) ▸ inside)
    have offB : v ≠ 22 := fun eq => closed.secondaryOutside ((moved.symm.trans (eq ▸ last)) ▸ inside)
    have originIn : v ∈ retained (missingPair hole) := ((interior_member.mp origin).resolve_left offA).resolve_left offB
    have target := (names_transport closed shape first last (frame_names.mpr originIn)).2
    have seen := Bool.or_eq_true_iff.mp (List.all_eq_true.mp covered v originIn)
    rcases seen with h | h
    · have path := TileScan.sweepReached_walk (List.contains_iff_mem.mp h)
      exact .inl (mem_component.mpr ⟨moved ▸ target,moved ▸ walk_transport closed shape first last path⟩)
    · have path := TileScan.sweepReached_walk (List.contains_iff_mem.mp h)
      exact .inr (mem_component.mpr ⟨moved ▸ target,moved ▸ walk_transport closed shape first last path⟩)

private theorem encl_permute {g : Graph} {e : Edge} {r t : List Nat} (perm : r.Perm t)
    (h : Enclosed g e r) : Enclosed g e t :=
  ⟨h.primary,h.secondary,h.distinct,fun _ used => h.contained (perm.mem_iff.mpr used),
    fun used => h.primaryOutside (perm.mem_iff.mpr used),
    fun used => h.secondaryOutside (perm.mem_iff.mpr used),
    fun x hx y hy edge => (h.isolated x (perm.mem_iff.mpr hx) y hy edge).imp id
      (fun w => w.imp id (fun z => perm.mem_iff.mp z))⟩

private theorem masked_adjacency_permute {g : Graph} {e : Edge} {r t : List Nat} (perm : r.Perm t)
    {x y : Nat} (a : x ∈ (TileMask.patch g e r).1) (b : y ∈ (TileMask.patch g e r).1) :
    adjacent (TileMask.patch g e r) x y = adjacent (TileMask.patch g e t) x y := by
  have moved : (TileMask.patch g e r).1.Perm (TileMask.patch g e t).1 := perm.cons _ |>.cons _
  have atA := moved.mem_iff.mp a
  have atB := moved.mem_iff.mp b
  apply Bool.eq_iff_iff.mpr
  change adjacent (induce (TileMask.mask g r) _) x y = true ↔ adjacent (induce (TileMask.mask g t) _) x y = true
  rw [induced_adjacent (kept := e.1::e.2::r) a b,induced_adjacent (kept := e.1::e.2::t) atA atB,
    TileMask.adjacent_mask,TileMask.adjacent_mask]
  exact and_congr_right (fun _ => or_congr perm.mem_iff perm.mem_iff)

theorem scan_complete_of_separate {g : Graph} {e hole : Edge} {r : List Nat} {u : Nat → Nat}
    (allowed : hole ∈ doubleCuts)
    (separate : AnchoredRefinement.separates (TilePartialBlueprint.badges hole) = true)
    (ready : TileMatcher.meeting (g,e,r) = true)
    (shape : TileKeys.Renames (double hole) (TileMask.patch g e r) u)
    (first : u 0 = e.1) (last : u 22 = e.2) : scan g ≠ none := by
  obtain ⟨closed,unique⟩ := TileMatcher.meeting_exact.mp ready
  obtain ⟨seedLeft,seedRight,recovered⟩ := combine_components allowed closed unique shape first last
  let a := component (frame (g,e),u (seedA hole))
  let b := component (frame (g,e),u (seedB hole))
  let t := joined a b
  have boundary := encl_permute recovered.symm closed
  have size := shape.names.length_eq
  rw [List.length_map] at size
  change (0::22::retained (missingPair hole)).length = (e.1::e.2::r).length at size
  have fixed : (retained (missingPair hole)).length = 19 :=
    beq_iff_eq.mp (List.all_eq_true.mp all_sizes hole allowed)
  have smaller : t.length = 19 := by
    have eq : t.length = r.length := recovered.length_eq
    simp only [List.length_cons] at size
    omega
  have arranged : TileKeys.Renames (double hole) (TileMask.patch g e t) u := by
    refine ⟨shape.names.trans (recovered.symm.cons _ |>.cons _),shape.unique,?_⟩
    intro x hx y hy
    exact (shape.edges x hx y hy).trans (masked_adjacency_permute recovered.symm
      (shape.names.mem_iff.mp (List.mem_map_of_mem hx)) (shape.names.mem_iff.mp (List.mem_map_of_mem hy)))
  exact scan_complete_for_union allowed separate
    (component_listed seedLeft) (component_listed seedRight) smaller
    (TileMatcher.meeting_exact.mpr ⟨boundary,List.nodup_dedup _⟩) arranged first last

end CanonicalResidual.ColourApexFold.TilePartialScan
