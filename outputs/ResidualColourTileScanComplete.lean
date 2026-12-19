import ResidualColourTileScan

namespace CanonicalResidual.ColourApexFold.TileScan

open TwoPortProjection (interior_member Enclosed)
open TwoPortProjection.Discovery (frame mem_available component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

def modelFrame (hole : Nat) : Graph := frame (TileBlueprint.graph hole,(0,22))

def start (hole : Nat) : Nat := (TileBlueprint.retained hole).headD 0

private theorem model_frame_names {hole x : Nat} :
    x ∈ (modelFrame hole).1 ↔ x ∈ TileBlueprint.retained hole := by
  constructor
  · intro here
    obtain ⟨vertex,first,last⟩ := mem_available.mp here
    change x ∈ 0::22::TileBlueprint.retained hole at vertex
    simpa only [List.mem_cons,first,last,false_or] using vertex
  · intro privateName
    have span := TileBlueprint.mem_retained.mp privateName
    exact mem_available.mpr ⟨interior_member.mpr (.inr (.inr privateName)),
      Nat.ne_of_gt span.1,Nat.ne_of_lt span.2.1⟩

private def mark (seen : List Nat) (e : Edge) : List Nat :=
  if seen.contains e.1 then
    if seen.contains e.2 then seen else e.2::seen
  else
    if seen.contains e.2 then e.1::seen else seen

private theorem mark_sound {g : Graph} {s : Nat} {seen : List Nat} {e : Edge} (listed : e ∈ g.2)
    (walks : ∀ z ∈ seen,Merge.Walk g.2 s z) :
    ∀ z ∈ mark seen e,Merge.Walk g.2 s z := by
  intro x found
  unfold mark at found
  split at found
  · rename_i left
    split at found
    · exact walks x found
    · rcases List.mem_cons.mp found with rfl | old
      · exact (walks e.1 (List.contains_iff_mem.mp left)).tail (.inl listed)
      · exact walks x old
  · split at found
    · rename_i right
      rcases List.mem_cons.mp found with rfl | old
      · exact (walks e.2 (List.contains_iff_mem.mp right)).tail (.inr listed)
      · exact walks x old
    · exact walks x found

private theorem pass_sound {g : Graph} {s : Nat} {links : List Edge} (inGraph : links ⊆ g.2)
    {seen : List Nat} (walks : ∀ z ∈ seen,Merge.Walk g.2 s z) :
    ∀ z ∈ links.foldl mark seen,Merge.Walk g.2 s z := by
  induction links generalizing seen with
  | nil => exact walks
  | cons e links ih =>
    exact ih (fun _ h => inGraph (List.mem_cons_of_mem _ h))
      (mark_sound (inGraph List.mem_cons_self) walks)

private def visit (g : Graph) (s : Nat) : List Nat := g.2.foldl mark (g.2.foldl mark [s])

private theorem visit_sound {g : Graph} {s x : Nat} (used : x ∈ visit g s) : Merge.Walk g.2 s x := by
  apply pass_sound (fun _ h => h) _ x used
  apply pass_sound (fun _ h => h)
  intro y present
  cases List.mem_singleton.mp present
  exact .refl

def connectedCheck (hole : Nat) : Bool :=
  (modelFrame hole).1.contains (start hole) &&
    (TileBlueprint.retained hole).all (visit (modelFrame hole) (start hole)).contains

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem blueprints_connected : TileBlueprint.holes.all connectedCheck = true := by decide +kernel

private theorem model_walk {hole x : Nat} (small : hole < 22) (here : x ∈ TileBlueprint.retained hole) :
    start hole ∈ TileBlueprint.retained hole ∧ Merge.Walk (modelFrame hole).2 (start hole) x := by
  have valid := List.all_eq_true.mp blueprints_connected hole (List.mem_range.mpr small)
  obtain ⟨startIn,covered⟩ := Bool.and_eq_true_iff.mp valid
  exact ⟨model_frame_names.mp (List.contains_iff_mem.mp startIn),
    visit_sound (List.contains_iff_mem.mp (List.all_eq_true.mp covered x here))⟩

private theorem member_relabel {g : Graph} {e : Edge} {r : List Nat} {hole : Nat} {move : Nat → Nat}
    (closed : Enclosed g e r) (shape : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch g e r) move)
    (first : move 0 = e.1) (last : move 22 = e.2) {x : Nat} (here : x ∈ TileBlueprint.retained hole) :
    move x ∈ r ∧ move x ∈ (frame (g,e)).1 := by
  have existsName : x ∈ (TileBlueprint.graph hole).1 := interior_member.mpr (.inr (.inr here))
  have span := TileBlueprint.mem_retained.mp here
  have away₁ : move x ≠ e.1 := fun eq =>
    (Nat.ne_of_gt span.1) (shape.unique _ existsName _ (TileBlueprint.first_listed hole) (eq.trans first.symm))
  have away₂ : move x ≠ e.2 := fun eq =>
    (Nat.ne_of_lt span.2.1) (shape.unique _ existsName _ (TileBlueprint.last_listed hole) (eq.trans last.symm))
  have used := interior_member.mp (shape.names.mem_iff.mp (List.mem_map_of_mem existsName))
  have inside := (used.resolve_left away₁).resolve_left away₂
  exact ⟨inside,mem_available.mpr ⟨closed.contained inside,away₁,away₂⟩⟩

private theorem model_arc_to_frame {g : Graph} {e : Edge} {r : List Nat} {hole : Nat} {move : Nat → Nat}
    (closed : Enclosed g e r) (shape : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch g e r) move)
    (first : move 0 = e.1) (last : move 22 = e.2) {x y : Nat} (arc : Merge.Arc (modelFrame hole).2 x y) :
    Merge.Arc (frame (g,e)).2 (move x) (move y) := by
  have pins (orient : Edge) (inFrame : orient ∈ (modelFrame hole).2) :
      orient.1 ∈ (modelFrame hole).1 ∧ orient.2 ∈ (modelFrame hole).1 :=
    (Bool.and_eq_true_iff.mp (List.mem_filter.mp inFrame).2).imp List.contains_iff_mem.mp List.contains_iff_mem.mp
  have xIn : x ∈ (modelFrame hole).1 := arc.elim (fun h => (pins _ h).1) (fun h => (pins _ h).2)
  have yIn : y ∈ (modelFrame hole).1 := arc.elim (fun h => (pins _ h).2) (fun h => (pins _ h).1)
  have x' := member_relabel closed shape first last (model_frame_names.mp xIn)
  have y' := member_relabel closed shape first last (model_frame_names.mp yIn)
  have xc : x ∈ (TileBlueprint.graph hole).1 := (mem_available.mp xIn).1
  have yc : y ∈ (TileBlueprint.graph hole).1 := (mem_available.mp yIn).1
  have adjacentModel : adjacent (TileBlueprint.graph hole) x y = true :=
    (induced_adjacent (g := TileBlueprint.graph hole) xIn yIn).symm.trans (adjacent_iff.mpr arc)
  have edge := (shape.edges _ xc _ yc).symm.trans adjacentModel
  have a : move x ∈ (TileMask.patch g e r).1 := interior_member.mpr (.inr (.inr x'.1))
  have b : move y ∈ (TileMask.patch g e r).1 := interior_member.mpr (.inr (.inr y'.1))
  have hostEdge := (TileMask.adjacent_mask.mp
    ((induced_adjacent (g := TileMask.mask g r) a b).symm.trans edge)).1
  exact adjacent_iff.mp ((induced_adjacent (g := g) x'.2 y'.2).trans hostEdge)

private theorem model_walk_to_frame {g : Graph} {e : Edge} {r : List Nat} {hole : Nat} {move : Nat → Nat}
    (closed : Enclosed g e r) (shape : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch g e r) move)
    (first : move 0 = e.1) (last : move 22 = e.2) {x y : Nat} (walk : Merge.Walk (modelFrame hole).2 x y) :
    Merge.Walk (frame (g,e)).2 (move x) (move y) := by
  induction walk with
  | refl => exact .refl
  | tail _ arc ih => exact ih.tail (model_arc_to_frame closed shape first last arc)

private theorem region_recovered {g : Graph} {e : Edge} {r : List Nat} {hole : Nat} {move : Nat → Nat}
    (small : hole < 22) (closed : Enclosed g e r) (nodup : r.Nodup)
    (shape : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch g e r) move)
    (first : move 0 = e.1) (last : move 22 = e.2) :
    let s := move (start hole)
    s ∈ (frame (g,e)).1 ∧ (component (frame (g,e),s)).Perm r := by
  let s := move (start hole)
  let recovered := component (frame (g,e),s)
  have valid := List.all_eq_true.mp blueprints_connected hole (List.mem_range.mpr small)
  have seedIn := model_frame_names.mp (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp valid).1)
  have seed := member_relabel closed shape first last seedIn
  have unique : recovered.Nodup := ((List.nodup_dedup _).filter _).filter _
  refine ⟨seed.2,(List.perm_ext_iff_of_nodup unique nodup).mpr (fun x => ⟨?_,?_⟩)⟩
  · intro inside
    exact TwoPortProjection.Discovery.component_in_enclosure (q := (g,e)) closed seed.1 inside
  · intro present
    have inPatch : x ∈ (TileMask.patch g e r).1 := interior_member.mpr (.inr (.inr present))
    obtain ⟨z,zIn,moved⟩ := List.mem_map.mp (shape.names.mem_iff.mpr inPatch)
    have a : z ≠ 0 := fun h => closed.primaryOutside ((moved.symm.trans (h ▸ first)) ▸ present)
    have b : z ≠ 22 := fun h => closed.secondaryOutside ((moved.symm.trans (h ▸ last)) ▸ present)
    have privateName : z ∈ TileBlueprint.retained hole := ((interior_member.mp zIn).resolve_left a).resolve_left b
    have walk := model_walk_to_frame closed shape first last (model_walk small privateName).2
    have available := (member_relabel closed shape first last privateName).2
    exact mem_component.mpr ⟨moved ▸ available,moved ▸ walk⟩

private theorem patch_permute {g : Graph} {e : Edge} {r t : List Nat} (perm : r.Perm t) {x y : Nat}
    (xIn : x ∈ (TileMask.patch g e r).1) (yIn : y ∈ (TileMask.patch g e r).1) :
    adjacent (TileMask.patch g e r) x y = adjacent (TileMask.patch g e t) x y := by
  have nodes : (TileMask.patch g e r).1.Perm (TileMask.patch g e t).1 := perm.cons _ |>.cons _
  have xt := nodes.mem_iff.mp xIn
  have yt := nodes.mem_iff.mp yIn
  have same : adjacent (TileMask.patch g e r) x y = true ↔ adjacent (TileMask.patch g e t) x y = true :=
    by
      change adjacent (induce (TileMask.mask g r) _) x y = true ↔
        adjacent (induce (TileMask.mask g t) _) x y = true
      rw [induced_adjacent (kept := e.1::e.2::r) xIn yIn,
        induced_adjacent (kept := e.1::e.2::t) xt yt,TileMask.adjacent_mask,TileMask.adjacent_mask]
      exact and_congr_right (fun _ => or_congr perm.mem_iff perm.mem_iff)
  exact Bool.eq_iff_iff.mpr same

theorem scan_complete {g : Graph} {e : Edge} {r : List Nat} {hole : Nat} {move : Nat → Nat}
    (small : hole < 22) (ready : TileMatcher.meeting (g,e,r) = true)
    (shape : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch g e r) move)
    (first : move 0 = e.1) (last : move 22 = e.2) : scan g ≠ none := by
  obtain ⟨closed,nodup⟩ := TileMatcher.meeting_exact.mp ready
  obtain ⟨seed,perm⟩ := region_recovered small closed nodup shape first last
  let s := move (start hole)
  let r' := component (frame (g,e),s)
  have boundary : Enclosed g e r' :=
    TwoPortProjection.Discovery.component_enclosed (q := (g,e)) (seed := s) closed.primary closed.secondary closed.distinct
  have rearranged : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch g e r') move := by
    refine ⟨shape.names.trans (perm.symm.cons _ |>.cons _),shape.unique,?_⟩
    intro x hx y hy
    exact (shape.edges x hx y hy).trans (patch_permute perm.symm
      (shape.names.mem_iff.mp (List.mem_map_of_mem hx)) (shape.names.mem_iff.mp (List.mem_map_of_mem hy)))
  exact scan_complete_for_component small seed (TileMatcher.meeting_exact.mpr ⟨boundary,perm.nodup_iff.mpr nodup⟩)
    rearranged first last

def sweepReached (g : Graph) (seed : Nat) : List Nat := visit g seed

theorem sweepReached_walk {g : Graph} {seed x : Nat} (present : x ∈ sweepReached g seed) :
    Merge.Walk g.2 seed x :=
  visit_sound present

end CanonicalResidual.ColourApexFold.TileScan
