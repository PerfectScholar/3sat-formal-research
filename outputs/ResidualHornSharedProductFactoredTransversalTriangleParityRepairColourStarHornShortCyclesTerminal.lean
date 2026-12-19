import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornShortCyclesRun

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.ShortCycles

open ColourApexFold (ShortCycleFree adjacent adjacent_iff induced_adjacent)
open ColourApexFold.TwoPortProjection.Discovery (component mem_component neighbours mem_neighbours)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open ThreePort (Triple Cut Ordered block regions innerFrame outsideNames mem_outside
  freeFor capped target Extends block_ordered candidate_ordered solveAt onBlocks collect codes)

set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

def LargeDegree (g : ColourGraph) (cap : Nat) : Prop :=
  ∀ x ∈ g.1, cap+3 ≤ (neighbours g x).length

private theorem listed_component {g : ColourGraph} {t : Triple} {r : List Nat}
    (used : r ∈ regions g (ThreePort.pins t)) (nonempty : r ≠ []) :
    ∃ s ∈ (innerFrame g (ThreePort.pins t)).1,r = component (innerFrame g (ThreePort.pins t),s) := by
  have actual := (List.mem_cons.mp used).resolve_left nonempty
  obtain ⟨s,seen,equal⟩ := List.mem_map.mp (List.mem_dedup.mp actual)
  exact ⟨s,seen,equal.symm⟩

theorem degree_forces_large_regions {g : ColourGraph} {t : Triple} {r : List Nat} {cap : Nat}
    (degree : LargeDegree g cap) (used : r ∈ regions g (ThreePort.pins t)) (nonempty : r ≠ []) :
    cap < r.length := by
  obtain ⟨seed,_,rfl⟩ := listed_component used nonempty
  let r := component (innerFrame g (ThreePort.pins t),seed)
  obtain ⟨x,inside⟩ := List.exists_mem_of_ne_nil r nonempty
  have fromSeed := mem_component.mp inside
  have live := (mem_outside.mp fromSeed.1).1
  have subset : neighbours g x ⊆ ThreePort.pins t ++ (r.filter fun y => y != x) := by
    intro y found
    obtain ⟨yv,yx,edge⟩ := mem_neighbours.mp found
    by_cases pin : y ∈ ThreePort.pins t
    · exact List.mem_append_left _ pin
    have outside : y ∈ outsideNames g (ThreePort.pins t) := mem_outside.mpr ⟨yv,pin⟩
    have inFrame := (induced_adjacent (g := g) fromSeed.1 outside).trans edge
    have both : y ∈ r := mem_component.mpr ⟨outside,fromSeed.2.tail (adjacent_iff.mp inFrame)⟩
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨both,(show (y != x) = true from bne_iff_ne.mpr yx)⟩)
  have upper : (neighbours g x).length ≤ (ThreePort.pins t ++ (r.filter fun y => y != x)).length :=
    List.Nodup.length_le_of_subset ((List.nodup_dedup g.1).filter _) subset
  have strict : (r.filter fun y => y != x).length < r.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨x,inside,by simp⟩
  have bound := degree x live
  simp only [List.length_append,ThreePort.pins,List.length_cons,List.length_nil] at upper
  change cap < r.length
  omega

private theorem block_remains_unknown {g : ColourGraph} {t : Triple} {r : List Nat} {cap : Nat}
    (valid : Ordered g t) (degree : LargeDegree g cap) (used : r ∈ regions g (ThreePort.pins t))
    (nonempty : r ≠ []) (k : ThreePort.PinCode) :
    capped cap (block g (ThreePort.pins t) r,t,k) = none := by
  have huge := degree_forces_large_regions degree used nonempty
  obtain ⟨_,_,shape⟩ := listed_component used nonempty
  have outside {x : Nat} (inside : x ∈ r) : x ∉ ThreePort.pins t := by
    rw [shape] at inside
    exact (mem_outside.mp (mem_component.mp inside).1).2
  have unique : r.Nodup := by
    rw [shape]
    exact (((List.nodup_dedup _).filter _).filter _)
  have thirdAway : t.2.2 ∉ r := fun inside => outside inside (by simp [ThreePort.pins])
  have freeBound : (t.2.2 :: r).length ≤ (freeFor (block g (ThreePort.pins t) r) t).length := by
    apply List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨thirdAway,unique⟩)
    intro x item
    apply mem_outside.mpr
    rcases List.mem_cons.mp item with rfl | inside
    · exact ⟨List.mem_append_left _ (by simp [ThreePort.pins]),
        by simp [(valid.2.1.trans valid.2.2).ne.symm,valid.2.2.ne.symm]⟩
    · refine ⟨List.mem_append_right _ inside,?_⟩
      intro notFree
      exact outside inside (by simpa [ThreePort.pins] using List.mem_append_left [t.2.2] notFree)
  have tooMany : ¬ (freeFor (block g (ThreePort.pins t) r) t).length ≤ cap+1 := by
    simp only [List.length_cons] at freeBound
    omega
  unfold capped
  exact ite_eq_right tooMany

private theorem boundary_default_yes {g : ColourGraph} {t : Triple} (valid : Ordered g t)
    (free : ShortCycleFree g) (cap : Nat) :
    capped cap (block g (ThreePort.pins t) [],t,(false,2)) = some true := by
  let h := block g (ThreePort.pins t) []
  have fit : Ordered h t := block_ordered (q := (g,t)) valid []
  have size : (freeFor h t).length ≤ 1 := by
    change (freeFor h t).length ≤ ([t.2.2] : List Nat).length
    have unique : (freeFor h t).Nodup := (List.nodup_dedup _).filter _
    apply List.Nodup.length_le_of_subset unique
    intro v used
    obtain ⟨listed,notPin⟩ := mem_outside.mp used
    change v ∈ ThreePort.pins t ++ [] at listed
    simp only [ThreePort.pins,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at listed
    have avoid₁ : v ≠ t.1 := fun eq => notPin (by simp [eq])
    have avoid₂ : v ≠ t.2.1 := fun eq => notPin (by simp [eq])
    exact List.mem_singleton.mpr ((listed.resolve_left avoid₁).resolve_left avoid₂)
  have eligible : (freeFor h t).length ≤ cap+1 := by omega
  have result : ∃ b,capped cap (h,t,(false,2)) = some b := by
    unfold capped
    rw [ite_eq_left eligible]
    exact ⟨_,rfl⟩
  obtain ⟨b,hit⟩ := result
  have proper : Extends h (ThreePort.pins t) (target t (false,2)) := by
    refine ⟨target t (false,2),?_,fun _ _ => rfl⟩
    intro x hx y hy adjacentH
    have xy := link_ne free ((induced_adjacent (g := g) hx hy).symm.trans adjacentH)
    change x ∈ ThreePort.pins t ++ [] at hx
    change y ∈ ThreePort.pins t ++ [] at hy
    simp only [ThreePort.pins,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> try contradiction
    all_goals
      simp only [ThreePort.target_first,ThreePort.target_second valid,ThreePort.target_third valid,ThreePort.thirdColour]
      decide
  have yes := (ThreePort.capped_exact cap fit (ColourApexFold.OnePortPeel.induced_scope _ _) hit).mpr proper
  rwa [yes] at hit

private theorem some_region {g : ColourGraph} {t : Triple} {cap : Nat} (valid : Ordered g t)
    (degree : LargeDegree g cap) : ∃ r ∈ regions g (ThreePort.pins t), r ≠ [] := by
  have uLive : t.1 ∈ g.1 := valid.1 (by simp [ThreePort.pins])
  have outside : ∃ v ∈ neighbours g t.1,v ∉ ThreePort.pins t := by
    by_contra never
    have sub : neighbours g t.1 ⊆ [t.2.1,t.2.2] := by
      intro v used
      have near : v ∈ ThreePort.pins t := Classical.byContradiction (fun no => never ⟨v,used,no⟩)
      simp only [ThreePort.pins,List.mem_cons,List.not_mem_nil,or_false] at near ⊢
      exact near.resolve_left (mem_neighbours.mp used).2.1
    have two : (neighbours g t.1).length ≤ ([t.2.1,t.2.2] : List Nat).length :=
      List.Nodup.length_le_of_subset ((List.nodup_dedup _).filter _) sub
    have high := degree t.1 uLive
    simp only [List.length_cons,List.length_nil] at two
    omega
  obtain ⟨v,link,avoid⟩ := outside
  have live : v ∈ (innerFrame g (ThreePort.pins t)).1 := mem_outside.mpr ⟨(mem_neighbours.mp link).1,avoid⟩
  let r := component (innerFrame g (ThreePort.pins t),v)
  refine ⟨r,List.mem_cons_of_mem _ (ColourApexFold.TilePartialScan.component_listed live),?_⟩
  exact List.ne_nil_of_mem (mem_component.mpr ⟨live,.refl⟩)

private theorem collect_requires_all {xs : List (Option Bool)} (hit : collect false xs = some true) :
    ∀ x ∈ xs, x = some true := by
  unfold collect at hit
  split at hit
  · contradiction
  split at hit
  · rename_i all
    exact fun x used => beq_iff_eq.mp (List.all_eq_true.mp all x used)
  · contradiction

private theorem collect_none_of_flags (want : Bool) (xs : List (Option Bool))
    (missing : xs.contains (some want) = false) (unfinished : xs.all (· == some (!want)) = false) :
    collect want xs = none := by
  unfold collect
  rw [missing,unfinished]
  rfl

theorem triple_attempt_stalls {g : ColourGraph} {t : Triple} {cap : Nat}
    (free : ShortCycleFree g) (valid : Ordered g t) (degree : LargeDegree g cap) :
    solveAt (capped cap) (g,t) = none := by
  obtain ⟨r,used,nonempty⟩ := some_region valid degree
  let reports (k : ThreePort.PinCode) :=
    (regions g (ThreePort.pins t)).map fun s => capped cap (block g (ThreePort.pins t) s,t,k)
  have pending (k : ThreePort.PinCode) : none ∈ reports k := by
    exact List.mem_map.mpr ⟨r,used,block_remains_unknown valid degree used nonempty k⟩
  have noYes (k : ThreePort.PinCode) : collect false (reports k) ≠ some true :=
    fun hit => by
      have impossible : (none : Option Bool) = some true := collect_requires_all hit none (pending k)
      cases impossible
  have openPhase : collect false (reports (false,2)) = none := by
    have noFalse : (some false : Option Bool) ∉ reports (false,2) := by
      intro bad
      obtain ⟨s,listed,eq⟩ := List.mem_map.mp bad
      by_cases empty : s = []
      · subst s
        rw [boundary_default_yes valid free cap] at eq
        cases eq
      · rw [block_remains_unknown valid degree listed empty] at eq
        cases eq
    have noAll : (reports (false,2)).all (· == some (!false)) = false := by
      apply Bool.eq_false_iff.mpr
      intro all
      have bad := beq_iff_eq.mp (List.all_eq_true.mp all none (pending (false,2)))
      cases bad
    have noHit : (reports (false,2)).contains (some false) = false :=
      Bool.eq_false_iff.mpr (fun h => noFalse (List.contains_iff_mem.mp h))
    exact collect_none_of_flags false _ noHit noAll
  unfold solveAt onBlocks ThreePort.blocks
  simp only [List.map_map]
  change collect true (codes.map fun k => collect false (reports k)) = none
  have noHit : (codes.map fun k => collect false (reports k)).contains (some true) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨k,_,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp found)
    exact noYes k eq
  have noAll : (codes.map fun k => collect false (reports k)).all (· == some (!true)) = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    have present : collect false (reports (false,2)) ∈ (codes.map fun k => collect false (reports k)) :=
      List.mem_map_of_mem (by decide : (false,2) ∈ codes)
    have bad := List.all_eq_true.mp all _ present
    rw [openPhase] at bad
    cases bad
  exact collect_none_of_flags true _ noHit noAll

theorem three_port_terminal_stalls {g : ColourGraph} {cap : Nat}
    (free : ShortCycleFree g) (degree : LargeDegree g cap) :
    ThreePort.solveGraph (capped cap) g = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro t used
  exact triple_attempt_stalls free (candidate_ordered used) degree

theorem two_stage_stalls {g : ColourGraph} {cap : Nat} (free : ShortCycleFree g) (degree : LargeDegree g cap) :
    Probe.solveGraph cap g = none := by
  obtain ⟨h,hit,names,_⟩ := reduces_to_original_relations free
  unfold Probe.solveGraph
  rw [hit]
  apply three_port_terminal_stalls (reduction_keeps_short_cycles free hit)
  intro x live
  rw [reduced_neighbours free hit]
  exact degree x (List.mem_dedup.mp (names ▸ live))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.ShortCycles
