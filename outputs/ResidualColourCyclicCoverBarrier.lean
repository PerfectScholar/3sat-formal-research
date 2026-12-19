import ResidualColourCyclicCoverGirth
import ResidualColourCyclicCoverFibres

namespace CanonicalResidual.ColourCyclicCover

open Cslib.Logic.PL
open ColourApexFold (Graph Edge Colourable VertexCritical ShortCycleFree adjacent adjacent_iff adjacent_symm induced_adjacent)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.OnePortPeel (Enclosed frame mem_available induced_scope induce_self)
open ColourApexFold.TwoPortProjection.Discovery (component mem_component neighbours mem_neighbours)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite)
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass (paritySource)
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
open StarHorn.Probe.ShortCycles (LargeDegree)
open StarHorn.Probe.Joint.LocalPositions.Sparse (asSimple LongCycles long_cycles_free long_cycles_raw_pending)
open StarHorn.Probe.Joint.EdgeClosure.Saturation

set_option maxRecDepth 18000
set_option maxHeartbeats 1450000

private theorem edge_names_ne {g : Graph} (loopless : Loopless g) {u v : Nat}
    (edge : adjacent g u v = true) : u ≠ v :=
  (adjacent_iff.mp edge).elim (loopless (u,v)) (fun stored => (loopless (v,u) stored).symm)

private theorem cannot_two_colour_outside {g : Graph} (free : ShortCycleFree g) (tooFew : ¬ Colourable g 4)
    (port : Option Nat) (apex : Nat) :
    ¬ ∃ side : Nat → Bool, ∀ u ∈ g.1, ∀ v ∈ g.1, port ≠ some u → port ≠ some v →
      adjacent g apex u = false → adjacent g apex v = false → adjacent g u v = true → side u ≠ side v := by
  rintro ⟨side,outside⟩
  apply tooFew
  let paint (v : Nat) : Fin 4 :=
    if port = some v then 3 else if adjacent g apex v then 2 else if side v then 1 else 0
  refine ⟨paint,?_⟩
  intro u hu v hv edge
  by_cases pu : port = some u <;> by_cases pv : port = some v
  · exact (edge_names_ne free.noLoop edge (Option.some.inj (pu.symm.trans pv))).elim
  · have apart := edge_names_ne free.noLoop edge
    cases h : adjacent g apex v <;> cases s : side v <;> simp [paint,pu,apart,h,s]
  · have apart := (edge_names_ne free.noLoop edge).symm
    cases h : adjacent g apex u <;> cases s : side u <;> simp [paint,pv,apart,h,s]
  · cases au : adjacent g apex u <;> cases av : adjacent g apex v
    · have apart := outside u hu v hv pu pv au av edge
      cases su : side u <;> cases sv : side v <;> simp_all [paint]
    · cases su : side u <;> simp [paint,pu,pv,au,av,su]
    · cases sv : side v <;> simp [paint,pu,pv,au,av,sv]
    · exact (free.noTriangle au edge ((adjacent_symm g v apex).trans av)).elim

private theorem frame_loopless {g : Graph} (loopless : Loopless g) (port : Option Nat) : Loopless (frame g port) :=
  fun e used => loopless e (List.mem_filter.mp used).1

private theorem frame_edges_lift_subset (g : Graph) (port : Option Nat) :
    (lift (frame g port)).2 ⊆ (lift g).2 := by
  intro e used
  obtain ⟨source,fromFrame,child⟩ := List.mem_flatMap.mp used
  exact List.mem_flatMap.mpr ⟨source,(List.mem_filter.mp fromFrame).1,child⟩

private theorem frame_lift_walk_stays {g : Graph} {port : Option Nat} {r : List Nat}
    (closed : Enclosed (lift g) port r) {x y : Nat} (starts : x ∈ r)
    (walk : Merge.Walk (lift (frame g (port.map base))).2 x y) : y ∈ r := by
  induction walk with
  | refl => exact starts
  | @tail a b _ edge ih =>
    have scope := lift_scoped (induced_scope g (ColourApexFold.OnePortPeel.available g (port.map base)))
    have reachesB : b ∈ (lift (frame g (port.map base))).1 :=
      edge.elim (fun h => (scope _ h).2) (fun h => (scope _ h).1)
    obtain ⟨alive,notPort⟩ := mem_available.mp (vertex_iff.mp reachesB)
    have liftedEdge : adjacent (lift g) a b = true :=
      adjacent_iff.mpr (edge.imp (fun h => frame_edges_lift_subset g (port.map base) h)
        (fun h => frame_edges_lift_subset g (port.map base) h))
    rcases closed.closed a ih b (vertex_iff.mpr alive) liftedEdge with atPort | inside
    · exact (notPort (by simp [atPort])).elim
    · exact inside

private theorem region_has_base_seed {g : Graph} {cap : Nat} (loopless : Loopless g) (degree : LargeDegree (lift g) cap)
    {port : Option Nat} {r : List Nat} (closed : Enclosed (lift g) port r) :
    ∃ (x : Nat) (i : Sheet), x ∈ (frame g (port.map base)).1 ∧ code x i ∈ r := by
  obtain ⟨v,seen⟩ := List.exists_mem_of_ne_nil _ closed.nonempty
  by_cases h : port.map base = some (base v)
  · have lower := degree v (closed.contained seen)
    have hasNeighbour : neighbours (lift g) v ≠ [] := by
      intro empty
      rw [empty,List.length_nil] at lower
      omega
    obtain ⟨w,near⟩ := List.exists_mem_of_ne_nil _ hasNeighbour
    obtain ⟨wLive,_,edge⟩ := mem_neighbours.mp near
    have apart := edge_names_ne loopless (adjacency_projects edge)
    have notRemoved : port.map base ≠ some (base w) := fun eq => apart (Option.some.inj (h.symm.trans eq))
    have wIn := (closed.closed v seen w wLive edge).resolve_left (fun eq => notRemoved (by simp [eq]))
    exact ⟨base w,sheet w,mem_available.mpr ⟨vertex_iff.mp wLive,notRemoved⟩,by simpa⟩
  · exact ⟨base v,sheet v,mem_available.mpr ⟨vertex_iff.mp (closed.contained seen),h⟩,by simpa⟩

private theorem region_outside_not_bipartite {g : Graph} {q cap : Nat}
    (free : ShortCycleFree g) (enough : 4 ≤ q) (critical : VertexCritical g q)
    (degree : LargeDegree (lift g) cap) {port : Option Nat} {r : List Nat} (closed : Enclosed (lift g) port r)
    (apex : Nat) (third : List Nat) (marked : ∀ v ∈ third, adjacent g apex (base v) = true) :
    ¬ Bipartite (NeighbourhoodThird.outside (NeighbourhoodComponent.piece (lift g) port r).2 third) := by
  rintro ⟨paint,bipartition⟩
  let removed := port.map base
  let off := frame g removed
  have offLoopless := frame_loopless free.noLoop removed
  have listed : removed ∈ NeighbourhoodComponent.ports g := by
    cases eq : port with
    | none => simp [removed,eq,NeighbourhoodComponent.ports]
    | some v =>
      have used := vertex_iff.mp (closed.outside v eq).1
      simp [removed,eq,NeighbourhoodComponent.ports,used]
  have connected (u : Nat) (hu : u ∈ off.1) (v : Nat) (hv : v ∈ off.1) : Merge.Walk off.2 u v :=
    NeighbourhoodComponent.CriticalBarrier.critical_frame_connected critical listed hu hv
  obtain ⟨root,start,rootLive,anchor⟩ := region_has_base_seed (cap := cap) free.noLoop degree closed
  have coloursOff : ∃ side : Nat → Bool, ∀ u ∈ off.1, ∀ v ∈ off.1,
      adjacent g apex u = false → adjacent g apex v = false → adjacent off u v = true → side u ≠ side v := by
    apply descend_two_colouring offLoopless rootLive connected start (fun u => adjacent g apex u = false) paint
    intro u _ v _ safeU safeV edge i reached
    let x := code u i
    let y := code v (i+offset u v)
    have lifted : Merge.Arc (lift off).2 x y :=
      adjacent_iff.mp ((adjacency_code_iff offLoopless).mpr ⟨edge,rfl⟩)
    have inX := frame_lift_walk_stays closed anchor reached
    have inY := frame_lift_walk_stays closed anchor (Relation.ReflTransGen.tail reached lifted)
    have keepX : x ∈ NeighbourhoodComponent.border (lift g) port r :=
      NeighbourhoodComponent.mem_border.mpr ⟨closed.contained inX,Or.inr inX⟩
    have keepY : y ∈ NeighbourhoodComponent.border (lift g) port r :=
      NeighbourhoodComponent.mem_border.mpr ⟨closed.contained inY,Or.inr inY⟩
    have joined : adjacent (lift g) x y = true := adjacent_iff.mpr
      (lifted.imp (fun h => frame_edges_lift_subset g removed h)
        (fun h => frame_edges_lift_subset g removed h))
    have inside := adjacent_iff.mp ((induced_adjacent keepX keepY).trans joined)
    have outsideX : x ∉ third := fun h => Bool.false_ne_true (safeU.symm.trans (by simpa [x] using marked x h))
    have outsideY : y ∉ third := fun h => Bool.false_ne_true (safeV.symm.trans (by simpa [y] using marked y h))
    rcases inside with forward | reverse
    · exact bipartition (x,y) (List.mem_filter.mpr ⟨forward,by simp [outsideX,outsideY]⟩)
    · exact (bipartition (y,x) (List.mem_filter.mpr ⟨reverse,by simp [outsideX,outsideY]⟩)).symm
  have tooFew : ¬ Colourable g 4 := by
    rintro ⟨p,proper⟩
    apply critical.1
    refine ⟨fun u => Fin.castLE enough (p u),?_⟩
    intro u hu v hv edge same
    exact proper u hu v hv edge (Fin.ext (congrArg (@Fin.val q) same))
  apply cannot_two_colour_outside free tooFew removed apex
  obtain ⟨side,works⟩ := coloursOff
  refine ⟨side,?_⟩
  intro u hu v hv awayU awayV safeU safeV edge
  have uOff : u ∈ off.1 := mem_available.mpr ⟨hu,awayU⟩
  have vOff : v ∈ off.1 := mem_available.mpr ⟨hv,awayV⟩
  exact works u uOff v vOff safeU safeV ((induced_adjacent uOff vOff).trans edge)

theorem region_guard_fails {g : Graph} {q cap : Nat} (free : ShortCycleFree g) (enough : 4 ≤ q)
    (critical : VertexCritical g q) (degree : LargeDegree (lift g) cap) {port : Option Nat} {r : List Nat}
    (closed : Enclosed (lift g) port r) : NeighbourhoodThird.guard (NeighbourhoodComponent.piece (lift g) port r) = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  rcases (NeighbourhoodThird.guard_iff _).mp good with bipartite | ⟨v,vIn,pass⟩
  · have impossible := region_outside_not_bipartite free enough critical degree closed 0 [] (by simp)
    exact impossible (by simpa [NeighbourhoodThird.outside] using bipartite)
  · let piece := NeighbourhoodComponent.piece (lift g) port r
    have marked (w : Nat) (seen : w ∈ ColourApexFold.shadows piece v) : adjacent g (base v) (base w) = true := by
      obtain ⟨wIn,edge⟩ := ColourApexFold.mem_shadows.mp seen
      exact adjacency_projects ((induced_adjacent vIn wIn).symm.trans edge)
    exact region_outside_not_bipartite free enough critical degree closed (base v) _ marked
      ((NeighbourhoodThird.accepts_set_exact _ _).mp pass).2

private theorem no_region_trim {g : Graph} (scope : Scoped g) (port : Option Nat)
    (nonePass : ∀ r ∈ NeighbourhoodComponent.regions (frame g port),
      NeighbourhoodThird.guard (NeighbourhoodComponent.piece g port r) = false) :
    NeighbourhoodComponent.trim g port = g := by
  let off := frame g port
  let parts := NeighbourhoodComponent.regions off
  let kept := (NeighbourhoodComponent.pendingRegions g port parts).flatten
  have names : NeighbourhoodComponent.border g port kept = g.1 := by
    apply List.filter_eq_self.mpr
    intro v live
    have inside : v ∈ NeighbourhoodComponent.border g port kept := by
      apply NeighbourhoodComponent.mem_border.mpr
      refine ⟨live,?_⟩
      by_cases atPort : port = some v
      · exact Or.inl atPort
      · have available : v ∈ off.1 := mem_available.mpr ⟨live,atPort⟩
        let r := component (off,v)
        have part : r ∈ parts := by
          change r ∈ NeighbourhoodComponent.regions off
          rw [NeighbourhoodComponent.regions_eq_flood]
          exact List.mem_dedup.mpr (List.mem_map_of_mem available)
        have chosen : r ∈ NeighbourhoodComponent.pendingRegions g port parts :=
          List.mem_filter.mpr ⟨part,by simp [nonePass r part]⟩
        exact Or.inr (List.mem_flatten.mpr ⟨r,chosen,mem_component.mpr ⟨available,.refl⟩⟩)
    exact (List.mem_filter.mp inside).2
  change ColourApexFold.induce g (NeighbourhoodComponent.border g port kept) = g
  rw [names]
  exact induce_self scope

theorem lift_guard_and_trim_stall {g : Graph} {q cap : Nat} (scope : Scoped g) (free : ShortCycleFree g)
    (enough : 4 ≤ q) (critical : VertexCritical g q) (degree : LargeDegree (lift g) cap) :
    NeighbourhoodThird.guard (lift g) = false ∧ NeighbourhoodComponent.run (lift g) = lift g := by
  have liftScope := lift_scoped scope
  have nonempty : (lift g).1 ≠ [] := by
    intro empty
    apply critical.1
    refine ⟨fun _ => ⟨0,by omega⟩,?_⟩
    intro u hu
    have h : code u 0 ∈ (lift g).1 := vertex_code_iff.mpr hu
    simp [empty] at h
  have whole : Enclosed (lift g) none (lift g).1 := {
    nonempty := nonempty
    contained := fun _ h => h
    outside := by simp
    closed := fun _ _ _ live _ => Or.inr live }
  have fullBorder : NeighbourhoodComponent.border (lift g) none (lift g).1 = (lift g).1 := by
    apply List.filter_eq_self.mpr
    intro v live
    exact (List.mem_filter.mp (NeighbourhoodComponent.mem_border.mpr ⟨live,Or.inr live⟩)).2
  have original : NeighbourhoodComponent.piece (lift g) none (lift g).1 = lift g := by
    unfold NeighbourhoodComponent.piece
    rw [fullBorder]
    exact induce_self liftScope
  constructor
  · rw [← original]
    exact region_guard_fails free enough critical degree whole
  · apply NeighbourhoodComponent.CriticalBarrier.run_same_if_no_proposal
    apply List.findSome?_eq_none_iff.mpr
    intro port listed
    have unchanged := no_region_trim liftScope port (fun r part => region_guard_fails free enough critical degree
      (NeighbourhoodComponent.region_enclosed listed part))
    simp [NeighbourhoodComponent.tryPort,unchanged]

private theorem incident_with_degree {g : Graph} {cap : Nat} (degree : LargeDegree g cap) : Incident g := by
  intro v live
  have lower := degree v live
  have neighboursHere : neighbours g v ≠ [] := by
    intro empty
    rw [empty,List.length_nil] at lower
    omega
  obtain ⟨u,seen⟩ := List.exists_mem_of_ne_nil _ neighboursHere
  rcases adjacent_iff.mp (mem_neighbours.mp seen).2.2 with forward | reverse
  · exact ⟨(v,u),forward,Or.inl rfl⟩
  · exact ⟨(u,v),reverse,Or.inr rfl⟩

def RawUndecided (cap : Nat) (g : ColourGraph) : Prop :=
  readColourGraph (paritySource (rawColourQuery g)) = some g ∧
    (∀ r ∈ rawColourQuery g, r.length ≤ 3) ∧ NeighbourhoodComponent.run g = g ∧
    NeighbourhoodComponent.solveCNF cap (rawColourQuery g) = none

theorem lift_raw_undecided_sat (cap : Nat) {g : Graph} {q : Nat} (scope : Scoped g) (unique : g.1.Nodup)
    (loopless : Loopless g) (long : LongCycles (asSimple g loopless) 20) (degree : LargeDegree g cap)
    (enough : 4 ≤ q) (critical : VertexCritical g q) :
    RawUndecided cap (lift g) ∧ (rawColourQuery (lift g)).Satisfiable := by
  have scopeLift := lift_scoped scope
  have freeLift := lift_loopless loopless
  have degreeLift := lift_large_degree loopless degree
  obtain ⟨fails,same⟩ := lift_guard_and_trim_stall scope (long_cycles_free loopless long) enough critical degreeLift
  have read : readColourGraph (paritySource (rawColourQuery (lift g))) = some (lift g) := by
    rw [raw_colour_source_exact (incident_with_degree degreeLift),read_colour_recovers scopeLift freeLift,
      List.dedup_eq_self.mpr (vertices_nodup unique)]
  refine ⟨⟨read,raw_colour_width _,same,?_⟩,?_⟩
  · have old := long_cycles_raw_pending scopeLift freeLift degreeLift (lift_long_cycles loopless long)
    have no : StarHorn.Probe.Joint.EdgeClosure.Saturation.solveGraph cap (lift g) = none := by
      simpa only [StarHorn.Probe.Joint.EdgeClosure.Saturation.solveCNF,read,Option.bind_some] using old
    simp [NeighbourhoodComponent.solveCNF,read,NeighbourhoodComponent.solveGraph,fails,
      NeighbourhoodComponent.fromReduction,same,no]
  · exact (raw_colour_query_exact _).mpr ((colour_query_exact scopeLift freeLift).mpr (lift_colourable loopless))

theorem exists_opposite_raw_undecided (cap : Nat) : ∃ g : ColourGraph,
    VertexCritical g (cap+4) ∧ RawUndecided cap g ∧ ¬ (rawColourQuery g).Satisfiable ∧
      RawUndecided cap (lift g) ∧ (rawColourQuery (lift g)).Satisfiable := by
  obtain ⟨g,loopless,scope,unique,degree,long,critical⟩ :=
    CanonicalResidual.HighGirthAlteration.exists_vertex_critical_high_girth cap (cap+4) (by omega)
  have enough : 3 ≤ cap+4 := by omega
  have same := NeighbourhoodComponent.CriticalBarrier.run_same_if_no_proposal
    (NeighbourhoodComponent.CriticalBarrier.locate_none_on_critical enough unique critical)
  obtain ⟨read,no⟩ := NeighbourhoodComponent.CriticalBarrier.raw_stalls_on_critical_high_girth cap enough scope unique
    loopless critical degree long
  have negative : ¬ (rawColourQuery g).Satisfiable := fun sat =>
    NeighbourhoodComponent.CriticalBarrier.critical_not_three_colourable enough critical
      ((colour_query_exact scope loopless).mp ((raw_colour_query_exact g).mp sat))
  obtain ⟨satPending,sat⟩ := lift_raw_undecided_sat cap scope unique loopless long degree (by omega) critical
  exact ⟨g,critical,⟨read,raw_colour_width g,same,no⟩,negative,satPending,sat⟩

#print axioms vertices_nodup
#print axioms lift_colourable
#print axioms lift_large_degree
#print axioms lift_long_cycles
#print axioms descend_two_colouring
#print axioms region_guard_fails
#print axioms lift_guard_and_trim_stall
#print axioms lift_raw_undecided_sat
#print axioms exists_opposite_raw_undecided

end CanonicalResidual.ColourCyclicCover
