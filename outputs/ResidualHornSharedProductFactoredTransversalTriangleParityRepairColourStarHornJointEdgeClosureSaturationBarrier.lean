import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointEdgeClosureSaturationNative
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornShortCyclesTerminal
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourRawNative
import ResidualColourDegreePaddingGirth

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Proper Colourable ShortCycleFree adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open ColourApexFold.DegreePaddingTemplate (span adj_cross graph_scope short_cycle_free min_degree)
open ColourApexFold.PairQuotient (normalize normalize_scoped normalize_adjacent)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 16500
set_option maxHeartbeats 1200000

def HasBipartition (g : ColourGraph) : Prop :=
  ∃ side : Nat → Bool, ∀ u v, adjacent g u v = true → side u ≠ side v

private def paintWith (side marked : Nat → Bool) (u : Nat) : Color :=
  if marked u then 2 else if side u then 1 else 0

private theorem paint_proper {g : ColourGraph} {side marked : Nat → Bool}
    (cross : ∀ u v, adjacent g u v = true → side u ≠ side v)
    (apart : ∀ u v, adjacent g u v = true → ¬ (marked u = true ∧ marked v = true)) :
    Proper g (paintWith side marked) := by
  intro u _ v _ edge
  have separation := cross u v edge
  have independent := apart u v edge
  cases hm : marked u <;> cases hn : marked v <;> cases hs : side u <;> cases ht : side v <;>
    simp_all [paintWith]

private theorem bipartite_colourable {g : ColourGraph} (bi : HasBipartition g) : Colourable g 3 := by
  obtain ⟨side,cross⟩ := bi
  exact ⟨paintWith side (fun _ => false),paint_proper cross (by simp)⟩

theorem distinct_vertices_can_differ {g : ColourGraph} (bi : HasBipartition g) {a b : Nat} (unequal : a ≠ b) :
    ∃ p : Nat → Color, Proper g p ∧ p a ≠ p b := by
  obtain ⟨side,cross⟩ := bi
  let marked := fun x : Nat => x == a
  have independent (u v : Nat) (edge : adjacent g u v = true) :
      ¬ (marked u = true ∧ marked v = true) := by
    rintro ⟨first,second⟩
    have firstEq : u = a := beq_iff_eq.mp first
    have secondEq : v = a := beq_iff_eq.mp second
    subst u
    subst v
    exact cross a a edge rfl
  refine ⟨paintWith side marked,paint_proper cross independent,?_⟩
  cases hs : side b <;> simp [paintWith,marked,hs,unequal.symm]

theorem nonedges_can_agree {g : ColourGraph} (bi : HasBipartition g) {a b : Nat}
    (missing : adjacent g a b = false) : ∃ p : Nat → Color, Proper g p ∧ p a = p b := by
  obtain ⟨side,cross⟩ := bi
  let marked := fun x : Nat => (x == a) || (x == b)
  have independent (u v : Nat) (edge : adjacent g u v = true) :
      ¬ (marked u = true ∧ marked v = true) := by
    rintro ⟨first,second⟩
    rcases (Bool.or_eq_true_iff.mp first).imp beq_iff_eq.mp beq_iff_eq.mp with left | left <;>
      rcases (Bool.or_eq_true_iff.mp second).imp beq_iff_eq.mp beq_iff_eq.mp with right | right <;>
      subst u <;> subst v
    · exact cross a a edge rfl
    · simp [missing] at edge
    · have rev := (ColourApexFold.adjacent_symm g a b).trans edge
      simp [missing] at rev
    · exact cross b b edge rfl
  exact ⟨paintWith side marked,paint_proper cross independent,by simp [paintWith,marked]⟩

theorem no_selection_on_bipartite {g : ColourGraph} (scope : Scoped g) (bi : HasBipartition g) :
    selected g = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e found
  obtain ⟨left,right,strict,_,bad⟩ := mem_selected.mp found
  obtain ⟨p,proper,different⟩ := distinct_vertices_can_differ bi (Nat.ne_of_lt strict)
  exact different (edge_forces_equality scope left right bad proper)

private theorem original_if_forced {g : ColourGraph} (bi : HasBipartition g) (t : Test)
    (valid : ∀ p : Nat → Color, Proper g p → valuation p (atomOf t) = true) :
    ShortCycles.Original g t := by
  obtain ⟨kind,a,b⟩ := t
  cases kind with
  | false =>
    change a = b
    by_contra different
    obtain ⟨p,proper,apart⟩ := distinct_vertices_can_differ bi different
    exact apart ((equal_bit _ _ _).mp (valid p proper))
  | true =>
    change adjacent g a b = true
    by_contra diff
    have no : adjacent g a b = false := Bool.eq_false_iff.mpr diff
    obtain ⟨p,proper,same⟩ := nonedges_can_agree bi no
    exact ((different_bit _ _ _).mp (valid p proper)) same

private theorem board_has_only_original {g : ColourGraph} (bi : HasBipartition g)
    {f : CNF Nat} (horn : f.IsHorn) (models : ∀ p : Nat → Color, Proper g p → f.eval (valuation p) = true)
    {t : Test} (known : (knownFacts f).contains (atomOf t) = true) : ShortCycles.Original g t := by
  change HornSAT.assignment f (atomOf t) = true at known
  apply original_if_forced bi
  intro p good
  have lower := HornSAT.assignment_le_of_eval horn (models p good) (atomOf t)
  rw [known] at lower
  cases value : valuation p (atomOf t) with
  | false => exact ((by decide : ¬ true ≤ false) (value ▸ lower)).elim
  | true => rfl

theorem transfer_shape {g : ColourGraph} {known : List Nat}
    (only : ∀ t, known.contains (atomOf t) = true → ShortCycles.Original g t) :
    (transfer g known).1 = g.1.dedup ∧ ∀ u v, adjacent (transfer g known) u v = adjacent g u v := by
  have fixed (v : Nat) : representative g known v = v := by
    unfold representative
    cases found : g.1.find? (fun u => known.contains (atom false u v)) with
    | none => rfl
    | some u =>
      have chosen := List.find?_some found
      change known.contains (atom false u v) = true at chosen
      exact only (false,(u,v)) chosen
  have idRep : representative g known = id := funext fixed
  have shape : transfer g known = (g.1.dedup,g.2 ++ extraEdges g known) := by
    unfold transfer
    rw [idRep]
    simp
  rw [shape]
  refine ⟨rfl,?_⟩
  intro a b
  have old {v w : Nat} (edge : (v,w) ∈ extraEdges g known) : (v,w) ∈ g.2 ∨ (w,v) ∈ g.2 :=
    adjacent_iff.mp (only (true,(v,w)) (List.mem_filter.mp edge).2)
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent_iff,List.mem_append]
  exact ⟨fun h => h.elim (fun forward => forward.elim Or.inl old)
    (fun back => back.elim Or.inr (fun extra => (old extra).symm)),
    fun h => h.elim (fun forward => .inl (.inl forward)) (fun back => .inr (.inl back))⟩

theorem profile_preserves {g h : ColourGraph} {cap : Nat} (free : ShortCycleFree g)
    (degree : ShortCycles.LargeDegree g cap) (names : h.1 = g.1.dedup)
    (links : ∀ u v, adjacent h u v = adjacent g u v) :
    ShortCycleFree h ∧ ShortCycles.LargeDegree h cap := by
  have noLoops (v : Nat) : adjacent g v v = false := by
    apply Bool.eq_false_iff.mpr
    intro sees
    rcases adjacent_iff.mp sees with loop | loop <;> exact free.noLoop _ loop rfl
  have smallerFree : ShortCycleFree h := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨u,v⟩ edge same
      change u = v at same
      subst v
      have bad : adjacent h u u = true := adjacent_iff.mpr (.inl edge)
      rw [links,noLoops] at bad
      cases bad
    · intro a b c ab bc ca
      simp only [links] at ab bc ca
      exact free.noTriangle ab bc ca
    · intro a b c d ac bd ab bc cd da
      simp only [links] at ab bc cd da
      exact free.noSquare ac bd ab bc cd da
  refine ⟨smallerFree,?_⟩
  intro v live
  have equal : neighbours h v = neighbours g v := by
    unfold neighbours
    rw [names,List.dedup_idem]
    apply List.filter_congr
    intro u _
    rw [links]
  rw [equal]
  exact degree v (List.mem_dedup.mp (names ▸ live))

theorem joint_stalls_on_bipartite {g : ColourGraph} {cap : Nat} (scope : Scoped g)
    (bi : HasBipartition g) (free : ShortCycleFree g) (degree : ShortCycles.LargeDegree g cap) :
    Joint.solveGraph cap g = none := by
  obtain ⟨p,proper⟩ := bipartite_colourable bi
  have accepts : HornSAT.solve (Joint.finish g) = true :=
    (HornSAT.solve_eq_true_iff _).mpr ⟨Joint.finish_horn _,valuation p,Joint.finish_models scope proper⟩
  have shape := transfer_shape (g := g) (fun t seen =>
    board_has_only_original bi (Joint.finish_horn g) (fun _ => Joint.finish_models scope) (t := t) seen)
  have profile := profile_preserves free degree shape.1 shape.2
  have stalls := ShortCycles.three_port_terminal_stalls profile.1 profile.2
  simpa [Joint.solveGraph,Joint.reduce,accepts] using stalls

private theorem closure_stalls_on_bipartite {g : ColourGraph} {cap : Nat} (scope : Scoped g)
    (bi : HasBipartition g) (free : ShortCycleFree g) (degree : ShortCycles.LargeDegree g cap) :
    EdgeClosure.solveGraph cap g = none := by
  obtain ⟨p,proper⟩ := bipartite_colourable bi
  have accepts : HornSAT.solve (facts g) = true :=
    (HornSAT.solve_eq_true_iff _).mpr ⟨facts_horn _,valuation p,facts_models scope proper⟩
  have shape := transfer_shape (g := g) (fun t seen =>
    board_has_only_original bi (facts_horn g) (fun _ => facts_models scope) (t := t) seen)
  let h := transfer g (knownFacts (facts g))
  have reduced : EdgeClosure.reduce g = some h := by simp [EdgeClosure.reduce,accepts,h]
  have smallerScope : Scoped h := reduce_scoped scope reduced
  have smallerBi : HasBipartition h := by
    obtain ⟨side,cross⟩ := bi
    exact ⟨side,fun u v edge => cross u v ((shape.2 u v).symm.trans edge)⟩
  have small := profile_preserves free degree shape.1 shape.2
  have first := joint_stalls_on_bipartite smallerScope smallerBi small.1 small.2
  have other := joint_stalls_on_bipartite scope bi free degree
  simp only [EdgeClosure.solveGraph,EdgeClosure.solveReduced,reduced,Option.elim_some,first,
    Option.orElse_none,other]

theorem normalized_profile {g : ColourGraph} (scope : Scoped g) :
    ∀ u v, adjacent (normalize (origin g)) u v = adjacent g u v := by
  intro u v
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro edge
    have live := (adjacent_iff.mp edge).elim (normalize_scoped _ _) (fun e => (normalize_scoped _ _ e).symm)
    rw [normalize_adjacent (g := origin g) live.1 live.2] at edge
    exact edge
  · intro edge
    have live := (adjacent_iff.mp edge).elim (scope _) (fun e => (scope _ e).symm)
    rw [normalize_adjacent (g := origin g) (List.mem_dedup.mpr live.1) (List.mem_dedup.mpr live.2)]
    exact edge

theorem bipartite_run_stops_at_start {g : ColourGraph} (scope : Scoped g) (bi : HasBipartition g) :
    run g = start g := by
  let first := normalize (origin g)
  have firstBi : HasBipartition first := by
    obtain ⟨side,cross⟩ := bi
    exact ⟨side,fun u v e => cross u v ((normalized_profile scope u v).symm.trans e)⟩
  obtain ⟨p,proper⟩ := bipartite_colourable firstBi
  have firstScope : Scoped first := normalize_scoped _
  have accepts : HornSAT.solve (facts first) = true :=
    (HornSAT.solve_eq_true_iff _).mpr ⟨facts_horn _,valuation p,facts_models firstScope proper⟩
  have fixed : advance (start g) = start g := by
    change step first = some first
    change (if HornSAT.solve (facts first) then
        if (selected first).isEmpty then some first else some (reanchor first (transfer first (knownFacts (facts first))))
        else none) = some first
    simp [accepts,no_selection_on_bipartite firstScope firstBi]
  exact Function.iterate_fixed fixed (fuel g)

private theorem normalized_bipartite_stalls {g : ColourGraph} {cap : Nat} (scope : Scoped g)
    (bi : HasBipartition g) (free : ShortCycleFree g) (degree : ShortCycles.LargeDegree g cap) :
    Joint.solveGraph cap (normalize (origin g)) = none := by
  let h := normalize (origin g)
  have links := normalized_profile scope
  have smallBi : HasBipartition h := by
    obtain ⟨side,cross⟩ := bi
    exact ⟨side,fun u v e => cross u v ((links u v).symm.trans e)⟩
  have small := profile_preserves (h := h) free degree rfl links
  exact joint_stalls_on_bipartite (normalize_scoped _) smallBi small.1 small.2

theorem saturation_stalls_on_bipartite {g : ColourGraph} {cap : Nat} (scope : Scoped g)
    (bi : HasBipartition g) (free : ShortCycleFree g) (degree : ShortCycles.LargeDegree g cap) :
    solveGraph cap g = none := by
  have bounded := normalized_bipartite_stalls scope bi free degree
  have oneRound := closure_stalls_on_bipartite scope bi free degree
  simp [solveGraph,solveCore,run_cached_eq,bipartite_run_stops_at_start scope bi,start,bounded,oneRound]

private abbrev degreeGraph := ColourApexFold.DegreePaddingTemplate.graph

private theorem template_bipartite (d : Nat) : HasBipartition (degreeGraph d) := by
  refine ⟨fun v => decide (v < span d),?_⟩
  intro u v edge
  rcases adj_cross edge with ⟨a,b⟩ | ⟨b,a⟩ <;> simp [a,b,Nat.not_lt_of_ge]

private theorem template_incident (cap : Nat) : Incident (degreeGraph (cap+3)) := by
  intro v live
  have nonempty : neighbours (degreeGraph (cap+3)) v ≠ [] := by
    have bound := min_degree (cap+3) v live
    intro no
    rw [no,List.length_nil] at bound
    omega
  obtain ⟨u,found⟩ := List.exists_mem_of_ne_nil _ nonempty
  rcases adjacent_iff.mp (mem_neighbours.mp found).2.2 with fwd | bwd
  · exact ⟨(v,u),fwd,.inl rfl⟩
  · exact ⟨(u,v),bwd,.inr rfl⟩

def unresolvedExample (cap : Nat) : CNF Nat := rawColourQuery (degreeGraph (cap+3))

theorem unresolved_example_width (cap : Nat) : ∀ r ∈ unresolvedExample cap,r.length ≤ 3 :=
  raw_colour_width _

theorem unresolved_example_satisfiable (cap : Nat) : (unresolvedExample cap).Satisfiable :=
  (raw_colour_query_exact _).mpr ((colour_query_exact (graph_scope _) (short_cycle_free (cap+3)).noLoop).mpr
    (bipartite_colourable (template_bipartite _)))

theorem unresolved_example_pending (cap : Nat) : solveCNF cap (unresolvedExample cap) = none := by
  have read : readColourGraph (paritySource (unresolvedExample cap)) = some (degreeGraph (cap+3)) := by
    have names : (degreeGraph (cap+3)).1.Nodup := List.nodup_range
    unfold unresolvedExample
    rw [raw_colour_source_exact (template_incident cap),
      read_colour_recovers (graph_scope _) (short_cycle_free (cap+3)).noLoop,
      List.dedup_eq_self.mpr names]
  have no := saturation_stalls_on_bipartite (graph_scope (cap+3)) (template_bipartite (cap+3))
    (short_cycle_free (cap+3)) (min_degree (cap+3))
  simp only [solveCNF,read,Option.bind_some,no]

#print axioms step_cases
#print axioms rounds_within
#print axioms run_fixed
#print axioms run_exhausted
#print axioms fixed_nonedges_survive
#print axioms run_exact
#print axioms cache_skips_fixed
#print axioms run_cached_eq
#print axioms solve_graph_keeps_answer
#print axioms solve_cnf_exact
#print axioms run_poly
#print axioms run_cached_poly
#print axioms solve_cnf_poly
#print axioms no_selection_on_bipartite
#print axioms bipartite_run_stops_at_start
#print axioms saturation_stalls_on_bipartite
#print axioms unresolved_example_width
#print axioms unresolved_example_satisfiable
#print axioms unresolved_example_pending

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation
