import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointEdgeClosureNative
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointMap
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointSeparation

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Colourable adjacent adjacent_symm adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.LargeGirthPiece (closed opened)
open ColourApexFold.LargeGirthPadding
  (pad image fragment vertex_image wire_mem link_cases image_high_iff image_high_unique
    image_injective image_zero image_private original_bound pad_scoped pad_exact)
open ColourApexFold.DegreeAttachment (attach attach_scope attach_exact source_vertex source_adjacent old_adjacent_exact)

set_option maxRecDepth 17000
set_option maxHeartbeats 1500000

private theorem edge_survives {g : ColourGraph} (e : Edge) {u v : Nat} (old : adjacent g u v = true) :
    adjacent (closeEdge g e) u v = true :=
  adjacent_iff.mpr ((adjacent_iff.mp old).imp (List.mem_cons_of_mem e) (List.mem_cons_of_mem e))

private theorem fresh_edge {g : ColourGraph} (u v : Nat) :
    adjacent (closeEdge g (u,v)) u v = true :=
  adjacent_iff.mpr (.inl List.mem_cons_self)

theorem mapped_opened_closes {g : ColourGraph} {name : Nat → Nat}
    (maps : MapsGraph opened g name) {e : Edge}
    (atPorts : e = (name 0,name 1) ∨ e = (name 1,name 0)) :
    refutesEdge g e = true := by
  have closedMap : MapsGraph closed (closeEdge g e) name := by
    refine ⟨maps.1,?_⟩
    intro f old
    by_cases closing : f = (0,1)
    · subst f
      rcases atPorts with rfl | rfl
      · exact fresh_edge _ _
      · exact (adjacent_symm _ _ _).trans (fresh_edge _ _)
    · exact edge_survives e (maps.2 f (List.mem_filter.mpr ⟨old,bne_iff_ne.mpr closing⟩))
  have bad := portable_refutation_under_map closedMap (t := (false,(2,3)))
    (target_listed true (by decide) (by decide)) seed_refutes_difference seed_refutes_equality
  simp [refutesEdge,bad]

theorem mapped_opened_selects {g : ColourGraph} {name : Nat → Nat}
    (maps : MapsGraph opened g name) (sorted : name 0 < name 1)
    (missing : adjacent g (name 0) (name 1) = false) :
    (name 0,name 1) ∈ selected g :=
  mem_selected.mpr ⟨maps.1 _ (by decide),maps.1 _ (by decide),sorted,missing,
    mapped_opened_closes maps (Or.inl rfl)⟩

private theorem tile_map {g : ColourGraph} (scope : Scoped g) {i : Nat} (hi : i < g.2.length) :
    MapsGraph opened (pad g) (image g i) := by
  refine ⟨?_,?_⟩
  · intro v used
    exact vertex_image scope hi ((List.mem_range.mp used).trans (by decide : (22:Nat) < 23))
  · intro e used
    exact adjacent_iff.mpr (.inl (wire_mem hi (List.mem_append_left _ used)))

private theorem padded_ports_missing {g : ColourGraph} (scope : Scoped g) (loopless : Loopless g)
    {i : Nat} (hi : i < g.2.length) : adjacent (pad g) (image g i 0) (image g i 1) = false := by
  apply Bool.eq_false_iff.mpr
  intro link
  obtain ⟨j,hj,a,b,ha,hb,near,atZero,atOne⟩ := link_cases link
  have high : ColourApexFold.ApexLift.bound g ≤ image g i 1 :=
    (image_high_iff scope hi (by decide)).mpr ⟨by decide,by decide⟩
  obtain ⟨rfl,rfl⟩ := image_high_unique scope hi hj (by decide) hb high atOne
  have origin : 0 = a := image_injective scope loopless hi (by decide) ha atZero
  subst a
  exact Bool.noConfusion ((by decide : adjacent fragment 0 1 = false).symm.trans near)

private theorem padded_ports_sorted {g : ColourGraph} (scope : Scoped g)
    {i : Nat} (hi : i < g.2.length) : image g i 0 < image g i 1 := by
  rw [image_zero]
  exact (original_bound scope hi).1.trans_le
    ((image_high_iff scope hi (by decide)).mpr ⟨by decide,by decide⟩)

attribute [local irreducible] attach pad

/-- No tile map is passed to the selector. This map certifies what the selector finds. -/
theorem every_padded_tile_selected {g : ColourGraph} (scope : Scoped g) (loopless : Loopless g)
    (degree : Nat) {i : Nat} (hi : i < g.2.length) :
    (image g i 0,image g i 1) ∈ selected (attach degree (pad g)) := by
  have before := tile_map scope hi
  have maps : MapsGraph opened (attach degree (pad g)) (image g i) :=
    ⟨fun v used => source_vertex (d := degree) (before.1 v used),
      fun e used => source_adjacent (d := degree) (before.2 e used)⟩
  have missing := padded_ports_missing scope loopless hi
  have low (j : Nat) (hj : j < 23) : image g i j < ColourApexFold.ApexLift.bound (pad g) :=
    ColourApexFold.ApexLift.below_bound (vertex_image scope hi hj)
  have missingStill : adjacent (attach degree (pad g)) (image g i 0) (image g i 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro newEdge
    have impossible := (old_adjacent_exact (g := pad g) (d := degree) (low 0 (by decide)) (low 1 (by decide))).mp newEdge
    rw [missing] at impossible
    cases impossible
  exact mapped_opened_selects maps (padded_ports_sorted scope hi) missingStill

theorem every_padded_tile_merged {g : ColourGraph} (scope : Scoped g) (loopless : Loopless g)
    (degree : Nat) {i : Nat} (hi : i < g.2.length)
    (accepted : HornSAT.solve (facts (attach degree (pad g))) = true) :
    representative (attach degree (pad g)) (knownFacts (facts (attach degree (pad g)))) (image g i 0) =
      representative (attach degree (pad g)) (knownFacts (facts (attach degree (pad g)))) (image g i 1) :=
  selected_representatives_agree (every_padded_tile_selected scope loopless degree hi) accepted

private def interiorAfterMerge (g : ColourGraph) (i : Nat) : List Nat :=
  (List.range 20).map (fun j => image g i (j+2))

theorem padding_saves_at_least_one_vertex_per_edge {g : ColourGraph} (scope : Scoped g) (loopless : Loopless g)
    (degree : Nat) {h : ColourGraph} (hit : reduce (attach degree (pad g)) = some h) :
    h.1.length + g.2.length ≤ (attach degree (pad g)).1.length := by
  let big := attach degree (pad g)
  let localCopies := (pad g).1.flatMap (ColourApexFold.DegreeAttachment.localNames (pad g) degree)
  let kept := (g.1 ++ (List.range g.2.length).flatMap (interiorAfterMerge g)) ++ localCopies
  change reduce big = some h at hit
  simp only [reduce] at hit
  split at hit
  · rename_i good
    obtain rfl := (Option.some.inj hit).symm
    let rep := representative big (knownFacts (facts big))
    have keptImage {v : Nat} (seen : v ∈ big.1) : rep v ∈ kept.map rep := by
      unfold big attach at seen
      rcases List.mem_append.mp seen with inPad | inCopy
      · unfold pad at inPad
        rcases List.mem_append.mp inPad with inSource | inTile
        · exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ inSource))
        · obtain ⟨i,index,generated⟩ := List.mem_flatMap.mp inTile
          obtain ⟨j,slot,rfl⟩ := List.mem_map.mp generated
          have hi := List.mem_range.mp index
          have hj : j < 21 := List.mem_range.mp slot
          cases j with
          | zero =>
            have absorbed : rep (image g i 0) = rep (image g i 1) :=
              every_padded_tile_merged scope loopless degree hi good
            have key : image g i 1 = ColourApexFold.LargeGirthPadding.offset g i + 0 := by
              rw [image_private (by decide : 0 < (1:Nat)) (by decide : (1:Nat) < 22)]
            change rep (ColourApexFold.LargeGirthPadding.offset g i + 0) ∈ kept.map rep
            rw [← key,← absorbed]
            have old : image g i 0 ∈ g.1 := by
              rw [image_zero]
              exact (scope _ (ColourApexFold.LargeGirthPadding.original_mem hi)).1
            exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ old))
          | succ j =>
            have indexAfter : j ∈ List.range 20 := List.mem_range.mpr (by omega)
            have key : image g i (j+2) = ColourApexFold.LargeGirthPadding.offset g i+j.succ := by
              rw [image_private (by omega : 0 < j+2) (by omega : j+2 < 22)]
              omega
            change rep (ColourApexFold.LargeGirthPadding.offset g i + j.succ) ∈ kept.map rep
            rw [← key]
            exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨i,index,List.mem_map_of_mem indexAfter⟩)))
      · exact List.mem_map_of_mem (List.mem_append_right _ inCopy)
    have subset : (big.1.map rep).dedup ⊆ kept.map rep := by
      intro v used
      obtain ⟨w,before,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
      exact keptImage before
    have bounded := List.Nodup.length_le_of_subset (List.nodup_dedup (big.1.map rep)) subset
    have outputLen : (transfer big (knownFacts (facts big))).1.length ≤ kept.length := by
      change ((big.1.map rep).dedup).length ≤ kept.length
      simpa only [List.length_map] using bounded
    have keepsCount : kept.length + g.2.length = big.1.length := by
      simp [kept,interiorAfterMerge,big,attach,pad,ColourApexFold.LargeGirthPadding.names,
        localCopies,List.length_flatMap]
      omega
    rw [← keepsCount]
    exact Nat.add_le_add_right outputLen _
  · cases hit

theorem colourable_padding_reduces {g : ColourGraph} (scope : Scoped g) (loopless : Loopless g)
    (degree : Nat) (nonempty : g.2 ≠ []) (colourable : Colourable g 3) :
    ∃ h, reduce (attach degree (pad g)) = some h ∧ Colourable h 3 ∧
      h.1.length < (attach degree (pad g)).1.dedup.length := by
  let big := attach degree (pad g)
  have scopeBig : Scoped big := attach_scope (d := degree) (pad_scoped scope)
  have paintBig : Colourable big 3 := (attach_exact (d := degree) (pad_scoped scope)).mpr ((pad_exact scope).mpr colourable)
  obtain ⟨p,proper⟩ := paintBig
  have accepted : HornSAT.solve (facts big) = true :=
    (HornSAT.solve_eq_true_iff _).mpr ⟨facts_horn _,valuation p,facts_models scopeBig proper⟩
  let h := transfer big (knownFacts (facts big))
  have hit : reduce big = some h := by simp [reduce,accepted,h]
  have first : 0 < g.2.length := List.length_pos_iff.mpr nonempty
  have used := every_padded_tile_selected scope loopless degree first
  exact ⟨h,hit,(reduce_exact scopeBig hit).mpr ⟨p,proper⟩,reduce_strict_size used hit⟩

#print axioms board_pullback
#print axioms compiled_pullback
#print axioms portable_refutation_under_map
#print axioms edge_forces_equality
#print axioms selected_representatives_agree
#print axioms reduce_exact
#print axioms reduce_strict_size
#print axioms solve_graph_keeps_answer
#print axioms solve_cnf_exact
#print axioms selected_poly
#print axioms reduce_poly
#print axioms solve_cnf_poly
#print axioms mapped_opened_selects
#print axioms every_padded_tile_selected
#print axioms every_padded_tile_merged
#print axioms padding_saves_at_least_one_vertex_per_edge
#print axioms colourable_padding_reduces

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure
