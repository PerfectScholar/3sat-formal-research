import ResidualColourCrownSideRegularizeDegree

namespace CanonicalResidual.ColourApexFold.CrownSideRegularize

open CrownRecovery (minimum)
open CrownSideRepair (leastRegion)
open TwoPortProjection.Discovery (mem_component)
open WideRelativeCompletion.PairCompatibility.ObservedColour (VertexWalk VertexConnected)

private theorem root_internal {g : Graph} {r : List Nat} {v : Nat} (inside : v ∈ r) (b : Bool) :
    root v b ∈ internalSites g r := mem_internal.mpr (.inl ⟨v,inside,b,rfl⟩)

private theorem chamber_internal {g : Graph} {r : List Nat} {v k j : Nat} (inside : v ∈ r)
    (hk : k < deficit g v) (b : Bool) (hj : j < target g) : chamber v k b j ∈ internalSites g r :=
  mem_internal.mpr (.inr ⟨v,inside,k,hk,b,j,hj,rfl⟩)

private theorem reverse_walk {g : Graph} {x y : Nat} (walk : VertexWalk g x y) : VertexWalk g y x := by
  induction walk with
  | refl => exact .refl
  | @tail prev next _ edge ih =>
    have back : VertexWalk g next prev := .single ((adjacent_symm ..).trans edge)
    exact back.trans ih

theorem minimum_connected {g : Graph} {r : List Nat} {v : Nat} (contained : r ⊆ g.1) (seed : v ∈ r)
    (connected : VertexConnected (induce g r)) : VertexConnected (induce (build g r) (minimum (build g r))) := by
  let input := build g r
  let part := induce input (minimum input)
  have inside {s : Site} (hs : s ∈ internalSites g r) : name s ∈ part.1 :=
    (minimum_region contained seed).mpr (List.mem_map_of_mem hs)
  have step {a b : Site} (ha : a ∈ internalSites g r) (hb : b ∈ internalSites g r)
      (hit : joined g a b = true) : VertexWalk part (name a) (name b) :=
    .single ((induced_adjacent (g := input) (inside ha) (inside hb)).trans
      ((joined_exact (List.mem_append_left _ ha) (List.mem_append_left _ hb)).mpr hit))
  have zero : 0 < target g := by simp [target]
  have one : 1 < target g := by unfold target; omega
  have port {w k : Nat} (hw : w ∈ r) (hk : k < deficit g w) (b : Bool) :
      VertexWalk part (name (root w b)) (name (chamber w k b 0)) :=
    step (root_internal hw b) (chamber_internal hw hk b zero) (root_chamber.mpr ⟨rfl,rfl,rfl⟩)
  have innerEdge {w k i j : Nat} (hw : w ∈ r) (hk : k < deficit g w) (hi : i < target g) (hj : j < target g)
      {a b : Bool} (off : a ≠ b) (nz : i ≠ 0 ∨ j ≠ 0) :
      VertexWalk part (name (chamber w k a i)) (name (chamber w k b j)) :=
    step (chamber_internal hw hk a hi) (chamber_internal hw hk b hj) (chamber_chamber.mpr ⟨rfl,rfl,off,nz⟩)
  have falseToTrue {w : Nat} (hw : w ∈ r) : VertexWalk part (name (root w false)) (name (root w true)) := by
    have openSlot := deficit_positive g w
    have a := port hw openSlot false
    have b := a.trans (innerEdge hw openSlot zero one (by decide : false ≠ true) (.inr (by decide : 1 ≠ 0)))
    have c := b.trans (innerEdge hw openSlot one one (by decide : true ≠ false) (.inl (by decide : 1 ≠ 0)))
    have d := c.trans (innerEdge hw openSlot one zero (by decide : false ≠ true) (.inl (by decide : 1 ≠ 0)))
    exact d.trans (reverse_walk (port hw openSlot true))
  have atCopy {w : Nat} (hw : w ∈ r) (b : Bool) : VertexWalk part (name (root w false)) (name (root w b)) := by
    cases b
    · exact .refl
    · exact falseToTrue hw
  have atChamber {w k j : Nat} (hw : w ∈ r) (hk : k < deficit g w) (b : Bool) (hj : j < target g) :
      VertexWalk part (name (root w false)) (name (chamber w k b j)) := by
    by_cases atPort : j = 0
    · subst j
      exact (atCopy hw b).trans (port hw hk b)
    · have differs : (!b) ≠ b := by cases b <;> decide
      exact ((atCopy hw (!b)).trans (port hw hk (!b))).trans (innerEdge hw hk zero hj differs (.inr atPort))
  have oldArc {a b : Nat} (hit : adjacent (induce g r) a b = true) :
      VertexWalk part (name (root a false)) (name (root b false)) := by
    have scope := OnePortPeel.induced_scope g r
    have live := (adjacent_iff.mp hit).elim (scope _) (fun e => (scope _ e).symm)
    have edge := (induced_adjacent (g := g) live.1 live.2).symm.trans hit
    exact step (root_internal live.1 false) (root_internal live.2 false) (root_root.mpr ⟨rfl,edge⟩)
  have follows {x y : Nat} (walk : VertexWalk (induce g r) x y) :
      VertexWalk part (name (root x false)) (name (root y false)) := by
    induction walk with
    | refl => exact .refl
    | tail _ edge ih => exact ih.trans (oldArc edge)
  have access {x : Nat} (hx : x ∈ part.1) : VertexWalk part (name (root v false)) x := by
    have found := (minimum_region contained seed).mp hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp found
    rcases mem_internal.mp hs with ⟨w,hw,b,rfl⟩ | ⟨w,hw,k,hk,b,j,hj,rfl⟩
    · exact (follows (connected v seed w hw)).trans (atCopy hw b)
    · exact (follows (connected v seed w hw)).trans (atChamber hw hk b hj)
  intro x hx y hy
  exact (reverse_walk (access hx)).trans (access hy)

theorem discovered_from_minimum {g : Graph} {r : List Nat} {v s x : Nat} (contained : r ⊆ g.1) (seed : v ∈ r)
    (connected : VertexConnected (induce g r)) (picked : s ∈ minimum (build g r)) :
    x ∈ leastRegion (build g r) s ↔ x ∈ region g r := by
  constructor
  · intro found
    exact (minimum_region contained seed).mp (mem_component.mp found).1
  · intro found
    have live := (minimum_region contained seed).mpr found
    have walk := minimum_connected contained seed connected _ picked _ live
    refine mem_component.mpr ⟨live,?_⟩
    clear live found
    induction walk with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail (adjacent_iff.mp edge)

theorem discovered_region {g : Graph} {r : List Nat} {v x : Nat} (contained : r ⊆ g.1) (seed : v ∈ r)
    (connected : VertexConnected (induce g r)) :
    x ∈ leastRegion (build g r) (name (root v false)) ↔ x ∈ region g r :=
  discovered_from_minimum contained seed connected
    ((minimum_region contained seed).mpr (List.mem_map_of_mem (root_internal seed false)))

end CanonicalResidual.ColourApexFold.CrownSideRegularize

namespace CanonicalResidual.ColourApexFold.CrownSideThreshold

open Site
open WideRelativeCompletion.PairCompatibility.ObservedColour (VertexWalk VertexConnected)

theorem region_connected {g : Graph} {u : Nat} (nonempty : u ∈ g.1) : VertexConnected (induce (wrapped g) (region g)) := by
  let inside := induce (wrapped g) (region g)
  have stemIn (c : Hue) : name (stem c) ∈ inside.1 :=
    List.mem_map_of_mem (List.mem_append_left _ (stem_sites_iff.mpr trivial))
  have cellIn {v : Nat} (hv : v ∈ g.1) {s : Site} (hs : s ∈ cellSites v) : name s ∈ inside.1 :=
    List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,hs⟩))
  have leftIn {v : Nat} (hv : v ∈ g.1) : name (left v) ∈ inside.1 := cellIn hv (cell_site_cases.mpr (.inl rfl))
  have rightIn {v : Nat} (hv : v ∈ g.1) : name (right v) ∈ inside.1 :=
    cellIn hv (cell_site_cases.mpr (.inr (.inl rfl)))
  have mRIn {v : Nat} (hv : v ∈ g.1) (i : Rule) : name (middleR v i) ∈ inside.1 :=
    cellIn hv (cell_site_cases.mpr (.inr (.inr ⟨i,.inl rfl⟩)))
  have mLIn {v : Nat} (hv : v ∈ g.1) (i : Rule) : name (middleL v i) ∈ inside.1 :=
    cellIn hv (cell_site_cases.mpr (.inr (.inr ⟨i,.inr rfl⟩)))
  have step {v : Nat} (hv : v ∈ g.1) (i : Rule) {a b : Site} (ha : name a ∈ inside.1) (hb : name b ∈ inside.1)
      (hit : (a,b) ∈ pathEdges v i) : VertexWalk inside (name a) (name b) :=
    .single ((induced_adjacent (g := wrapped g) ha hb).trans
      (adjacent_sites.mpr (.inl (edge_cases.mpr (.inr (.inl ⟨v,hv,i,hit⟩))))))
  have leftToR {v : Nat} (hv : v ∈ g.1) (i : Rule) : VertexWalk inside (name (left v)) (name (middleR v i)) :=
    step hv i (leftIn hv) (mRIn hv i) (by simp [pathEdges])
  have leftToL {v : Nat} (hv : v ∈ g.1) (i : Rule) : VertexWalk inside (name (left v)) (name (middleL v i)) :=
    (leftToR hv i).trans (step hv i (mRIn hv i) (mLIn hv i) (by simp [pathEdges]))
  have leftToRight {v : Nat} (hv : v ∈ g.1) : VertexWalk inside (name (left v)) (name (right v)) :=
    (leftToL hv 0).trans (step hv 0 (mLIn hv 0) (rightIn hv) (by simp [pathEdges]))
  have leftToStem {v : Nat} (hv : v ∈ g.1) (c : Hue) : VertexWalk inside (name (left v)) (name (stem c)) := by
    have complete : ∀ c : Hue,∃ i : Rule,last i = c := by decide +kernel
    obtain ⟨i,rfl⟩ := complete c
    exact (leftToR hv i).trans (step hv i (mRIn hv i) (stemIn _) (by simp [pathEdges]))
  have access (x : Nat) (live : x ∈ inside.1) : VertexWalk inside (name (stem 0)) x := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp live
    rcases List.mem_append.mp hs with fixed | cell
    · have isStem := stem_sites_iff.mp fixed
      cases s with
      | stem c => exact (CrownSideRegularize.reverse_walk (leftToStem nonempty 0)).trans (leftToStem nonempty c)
      | _ => exact isStem.elim
    · obtain ⟨v,hv,e | e | ⟨i,e | e⟩⟩ := interior_site_cases.mp cell
      all_goals rw [e]
      · exact CrownSideRegularize.reverse_walk (leftToStem hv 0)
      · exact (CrownSideRegularize.reverse_walk (leftToStem hv 0)).trans (leftToRight hv)
      · exact (CrownSideRegularize.reverse_walk (leftToStem hv 0)).trans (leftToR hv i)
      · exact (CrownSideRegularize.reverse_walk (leftToStem hv 0)).trans (leftToL hv i)
  intro x hx y hy
  exact (CrownSideRegularize.reverse_walk (access x hx)).trans (access y hy)

end CanonicalResidual.ColourApexFold.CrownSideThreshold
