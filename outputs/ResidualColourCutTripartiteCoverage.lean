import ResidualColourCutTripartiteLeaves
import ResidualColourHallDominatingPair
import ResidualColourCutFactorNative

namespace CanonicalResidual.ColourApexFold.CutFactor.JoinedTripartite

open ColourDomain.HallPeel (neighbourhood mem_neighbourhood)

private theorem same_arm_edge {i : Fin 3} {a b : Nat} (ha : a < 8) (hb : b < 8)
    (edge : adjacent joined (vertex i a) (vertex i b) = true) : role a ≠ role b := by
  have forward {x y : Nat} (hx : x < 8) (hy : y < 8)
      (ordered : (vertex i x,vertex i y) ∈ joined.2) : role x ≠ role y := by
    rcases edge_view ordered with ⟨j,root,_⟩ | ⟨j,u,v,used,one,two⟩
    · unfold vertex at root
      omega
    · obtain ⟨ru,rv,diff⟩ := links_roles used
      have same : i = j := unique_arm (arm_offset i hx) (one.symm ▸ arm_offset j ru)
      subst j
      unfold vertex at one two
      have eqX : x = u := by omega
      have eqY : y = v := by omega
      rw [eqX,eqY]
      exact diff
  exact (adjacent_iff.mp edge).elim (forward ha hb) (fun rev => (forward hb ha rev).symm)

attribute [local irreducible] ColourDomain.HallPeel.afterProbes in
private theorem empty_core_accepts {g : Graph} (noneLive : g.1 = []) :
    ColourDomain.HallPeel.solveCore g = some true := by
  let q : ColourDomain.State := (g,ColourDomain.initialise g)
  have width : ColourDomain.HallPeel.NarrowTable q := by
    intro v live
    change v ∈ g.1 at live
    rw [noneLive] at live
    exact (List.not_mem_nil live).elim
  have finish := ColourDomain.HallPeel.after_probes_defined_of_narrow width
  have yes : ColourDomain.Feasible q := by
    apply (show ColourDomain.Feasible (g,ColourDomain.initialise g) ↔ Colourable g 3 from
      exists_congr (ColourDomain.initialise_exact g)).mpr
    refine ⟨fun _ => 0,fun x hx _ _ _ => ?_⟩
    rw [noneLive] at hx
    exact (List.not_mem_nil hx).elim
  cases h : ColourDomain.HallPeel.afterProbes q with
  | none => exact (finish h).elim
  | some b =>
    have answer := (ColourDomain.HallPeel.after_probes_exact h).mpr yes
    subst b
    change (ColourDomain.HallPeel.afterProbes q).orElse (fun _ => ColourDomain.HallPeel.scan q) = some true
    rw [h]
    rfl

attribute [local irreducible] ColourDomain.HallPeel.solveCore in
private theorem stable_leaf_accepted {xs : List Nat} (within : xs.Sublist joined.1)
    (stable : ∀ cut,¬ Valid (induce joined xs) cut) :
    ColourDomain.HallPeel.solveGraph (induce joined xs) = some true := by
  let localGraph := induce joined xs
  let keep := ColourDomain.HallPeel.survivors (localGraph,ColourDomain.initialise localGraph)
  let g := induce localGraph keep
  have keeps : keep.Sublist xs := ColourDomain.HallPeel.survivors_sublist (localGraph,ColourDomain.initialise localGraph)
  have stays : keep ⊆ joined.1 := fun _ used => within.subset (keeps.subset used)
  have noLoop (v : Nat) (live : v ∈ localGraph.1) : adjacent localGraph v v = false :=
    (induced_adjacent (g := joined) live live).trans (joined_loopless v (within.subset live))
  have coreDegree : ColourDomain.HallPeel.DegreeCore localGraph keep :=
    (ColourDomain.HallPeel.survivors_is_greatest_degree_core localGraph noLoop).1
  change ColourDomain.HallPeel.solveCore g = some true
  by_cases empty : keep = []
  · exact empty_core_accepts empty
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ empty
  have full : g = induce joined keep := OnePortPeel.induce_twice keeps.subset
  have limit := coreDegree.2 a ha
  have adjacencyCount : (neighbourhood g a).length ≤ keep.length :=
    (List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)
  have grow : 3 ≤ xs.length := limit.trans (adjacencyCount.trans keeps.length_le)
  obtain ⟨i,host⟩ := stable_leaf_single_arm within.subset (within.nodup List.nodup_range) grow stable
  have another : ∃ b,b ∈ neighbourhood g a := by
    apply List.exists_mem_of_ne_nil
    intro none
    change 3 ≤ (neighbourhood g a).length at limit
    simp only [none,List.length_nil] at limit
    omega
  obtain ⟨b,hb⟩ := another
  obtain ⟨bLive,ab⟩ := mem_neighbourhood.mp hb
  obtain ⟨ka,kaSmall,asIndex⟩ := arm_view (host (keeps.subset ha))
  obtain ⟨kb,kbSmall,bsIndex⟩ := arm_view (host (keeps.subset bLive))
  have baseLink : adjacent joined a b = true := by
    rw [full] at ab
    exact (induced_adjacent (g := joined) ha bLive).symm.trans ab
  have unequal : a ≠ b := by
    intro same
    rw [← same] at baseLink
    exact Bool.false_ne_true ((joined_loopless a (stays ha)).symm.trans baseLink)
  have roles : role ka ≠ role kb :=
    same_arm_edge kaSmall kbSmall (asIndex.symm ▸ bsIndex.symm ▸ baseLink)
  have linkTo (u v : Nat) (hu : u ∈ keep) (hv : v ∈ keep) (edge : adjacent joined u v = true) :
      adjacent g u v = true := by
    rw [full]
    exact (induced_adjacent hu hv).trans edge
  have dom : ColourDomain.HallPeel.Dominates g (a,b) := by
    intro v used
    obtain ⟨k,small,label⟩ := arm_view (host (keeps.subset used))
    by_cases first : role ka = role k
    · have diff : role kb ≠ role k := fun same => roles (first.trans same.symm)
      have arc := adjacent_offsets i kbSmall small diff
      exact .inr (.inr (.inr (linkTo b v bLive used (bsIndex ▸ label ▸ arc))))
    · have arc := adjacent_offsets i kaSmall small first
      exact .inr (.inr (.inl (linkTo a v ha used (asIndex ▸ label ▸ arc))))
  have colour : Colourable g 3 := by
    rw [full]
    exact ⟨baseline,restrict_proper baseline_proper stays⟩
  exact ColourDomain.HallPeel.solve_core_accepts_dominating_pair
    (g := g) (e := (a,b)) ha bLive unequal dom colour

theorem joined_prepare : prepare joined = joined := by
  unfold prepare
  have distinct : joined.1.Nodup := List.nodup_range
  have same : joined.1.dedup = joined.1 := distinct.dedup
  rw [same]
  exact OnePortPeel.induce_self joined_scope

private theorem factor_sublist_bound {g : Graph} {xs : List Nat} (used : xs ∈ factor g) :
    xs.Sublist (prepare g).1 := by
  change xs ∈ (sweep (prepare g))^[((prepare g).1.length+1)] [(prepare g).1] at used
  exact iterate_sublist (prepare g) _ used

attribute [local irreducible] ColourDomain.HallPeel.solveGraph solvePieces factor prepare in
theorem joined_accepted_after_factor : solveGraph joined = some true := by
  change solvePieces (prepare joined) (factor joined) = some true
  apply solve_pieces_accepts (g := prepare joined) (parts := factor joined)
  intro xs used
  have sub := factor_sublist_bound (g := joined) used
  rw [joined_prepare] at sub ⊢
  have noCut := no_cut_in_factor joined used
  rw [joined_prepare] at noCut
  exact stable_leaf_accepted sub noCut

end CanonicalResidual.ColourApexFold.CutFactor.JoinedTripartite
