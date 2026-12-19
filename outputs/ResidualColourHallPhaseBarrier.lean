import ResidualColourHallFixedSupport

/-! A flexible subgraph after every feasible pin obstructs the direct fixed point. -/
namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel

private theorem eligible_names {g : Graph} {e : Edge}
    (used : e ∈ TileScan.orderedCuts g) : e.1 ∈ g.1 ∧ e.2 ∈ g.1 := by
  rcases List.mem_append.mp used with one | two
  · have names := TwoPortProjection.Discovery.mem_pairs.mp one
    exact ⟨names.1,names.2.1⟩
  · obtain ⟨back,listed,rfl⟩ := List.mem_map.mp two
    have names := TwoPortProjection.Discovery.mem_pairs.mp listed
    exact ⟨names.2.1,names.1⟩

def FlexiblePhases (g : Graph) : Prop :=
  ∀ e : Edge,e.1 ∈ g.1 → e.2 ∈ g.1 → ∀ same : Bool,Pinned g e same →
    ∃ xs,xs ≠ [] ∧ FlexibleCore (g,seeded (initialise g) e same) xs

attribute [local irreducible] trial forced shrink afterProbes in
theorem flexible_phase_never_accepts {g : Graph} (flex : FlexiblePhases g)
    {e : Edge} (a : e.1 ∈ g.1) (b : e.2 ∈ g.1) (same : Bool) :
    atPhase (g,initialise g) e same ≠ some true := by
  intro hit
  have pinned := (phase_exact (g := g) (e := e) (same := same) (answer := true) a b hit).mp rfl
  obtain ⟨xs,present,free⟩ := flex e a b same pinned
  have misses := trial_misses_flexible_core present free
  change trial (g,seeded (initialise g) e same) = some true at hit
  have impossible : (none : Option Bool) = some true := misses.symm.trans hit
  cases impossible

attribute [local irreducible] trial forced shrink afterProbes in
theorem scan_misses_flexible_phases {g : Graph} (sat : Colourable g 3) (flex : FlexiblePhases g) :
    scan (g,initialise g) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro e used
  obtain ⟨a,b⟩ := eligible_names used
  cases h : atPair (g,initialise g) e with
  | none => rfl
  | some value =>
    have correct := (at_pair_exact (g := g) (e := e) a b h).mpr sat
    subst value
    have atLeastOne : ∀ x y,combine x y = some true → x = some true ∨ y = some true := by decide +kernel
    change combine (atPhase (g,initialise g) e true) (atPhase (g,initialise g) e false) = some true at h
    exact ((atLeastOne _ _ h).elim (flexible_phase_never_accepts flex a b true)
      (flexible_phase_never_accepts flex a b false)).elim

attribute [local irreducible] trial forced shrink afterProbes in
theorem solve_core_misses_flexible_phases {g : Graph} {xs : List Nat} (present : xs ≠ [])
    (free : FlexibleCore (g,initialise g) xs) (sat : Colourable g 3) (flex : FlexiblePhases g) :
    solveCore g = none := by
  change (afterProbes (g,initialise g)).orElse (fun _ => scan (g,initialise g)) = none
  rw [after_probes_misses_flexible_core present free]
  exact scan_misses_flexible_phases sat flex

theorem peel_graph_fixed_of_degree_core {g : Graph} (scope : PairQuotient.ScopedEdges g)
    (noLoop : ∀ v ∈ g.1,adjacent g v v = false)
    (dense : DegreeCore g g.1) : peelGraph g = g := by
  have stable := (stable_full_iff_degree_core noLoop).mpr dense
  have fixed : step (g,initialise g) g.1 = g.1 :=
    List.filter_eq_self.mpr (fun v used => by simp only [stable.2 v used,Bool.not_false])
  have names : survivors (g,initialise g) = g.1 := Function.iterate_fixed fixed _
  change induce g (survivors (g,initialise g)) = g
  rw [names]
  exact OnePortPeel.induce_self scope

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel
