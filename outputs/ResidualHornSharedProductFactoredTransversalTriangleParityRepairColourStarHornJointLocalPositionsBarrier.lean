import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointLocalPositionsLearning

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge ShortCycleFree adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open EdgeClosure (closeEdge eligible selected mem_selected)
open EdgeClosure.Saturation (transfer_shape profile_preserves normalized_profile)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 15800
set_option maxHeartbeats 1200000

noncomputable section

/-- The local assumptions needed on the original graph, with no independent oracle for augmented graphs. -/
structure SeedOptions {g : ColourGraph} (strategy : Strategy g) where
  empty : ∃ p, strategy.position ∅ p
  single : ∀ t : Test, ¬ ShortCycles.Original g t →
    ∃ p, strategy.position (support t) p ∧ readsTest p (other t)
  withEdge : ∀ e : Edge, eligible g e = true → ∀ t : Test,
    ¬ ShortCycles.Original (closeEdge g e) t →
    ∃ p, strategy.position (support (true,e) ∪ support t) p ∧ readsTest p (true,e) ∧ readsTest p (other t)

structure Envelopes {g : ColourGraph} (strategy : Strategy g) (h : ColourGraph) where
  source : Witnesses strategy h
  added : ∀ e : Edge, eligible h e = true → Witnesses strategy (closeEdge h e)

theorem strategy_colours_small_graph {g : ColourGraph} (strategy : Strategy g)
    (seed : SeedOptions strategy) (width : g.1.toFinset.card ≤ 10) : ColourApexFold.Colourable g 3 := by
  obtain ⟨p,openPos⟩ := seed.empty
  obtain ⟨q,pos,_⟩ := strategy.extend (Finset.empty_subset g.1.toFinset) width openPos
  exact ⟨q,fun u hu v hv edge => strategy.separates pos (List.mem_toFinset.mpr hu)
    (List.mem_toFinset.mpr hv) edge⟩

private theorem supported_extra_edge {g : ColourGraph} {e : Edge} {p : Nat → Color}
    (different : readsTest p (true,e)) : ExtraEdges g (closeEdge g e) (support (true,e)) p := by
  intro u v link
  rcases adjacent_iff.mp link with forward | reversed
  · rcases List.mem_cons.mp forward with same | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact .inr ⟨by simp [support],by simp [support],different⟩
    · exact .inl (adjacent_iff.mpr (.inl old))
  · rcases List.mem_cons.mp reversed with same | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact .inr ⟨by simp [support],by simp [support],Ne.symm different⟩
    · exact .inl (adjacent_iff.mpr (.inr old))

def build_envelopes {g : ColourGraph} {strategy : Strategy g} (seed : SeedOptions strategy) :
    Envelopes strategy g where
  source := {
    edgePins := ∅
    edgeWidth := by simp
    openPosition := by
      obtain ⟨p,ok⟩ := seed.empty
      exact ⟨p,ok,fun _ _ => Or.inl⟩
    oppositePosition := by
      intro t needed
      obtain ⟨p,ok,other⟩ := seed.single t needed
      exact ⟨p,by simpa using ok,(fun _ _ => Or.inl),other⟩ }
  added e allowed := {
    edgePins := support (true,e)
    edgeWidth := support_card _
    openPosition := by
      have distinct : e.1 < e.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).1
      have needed : ¬ ShortCycles.Original g (false,e) := Nat.ne_of_lt distinct
      obtain ⟨p,ok,other⟩ := seed.single (false,e) needed
      exact ⟨p,ok,supported_extra_edge other⟩
    oppositePosition := by
      intro t needed
      obtain ⟨p,ok,edge,other⟩ := seed.withEdge e allowed t needed
      exact ⟨p,ok,supported_extra_edge edge,other⟩ }

private theorem same_adjacency_after_edge {g h : ColourGraph} (links : ∀ u v, adjacent g u v = adjacent h u v)
    (e : Edge) : ∀ u v, adjacent (closeEdge g e) u v = adjacent (closeEdge h e) u v := by
  intro u v
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent_iff,closeEdge,List.mem_cons]
  have old : ((u,v) ∈ g.2 ∨ (v,u) ∈ g.2) ↔ ((u,v) ∈ h.2 ∨ (v,u) ∈ h.2) := by
    rw [← adjacent_iff,← adjacent_iff,links]
  tauto

private def move_witnesses {g h t : ColourGraph} {strategy : Strategy g}
    (w : Witnesses strategy h) (links : ∀ u v, adjacent h u v = adjacent t u v) : Witnesses strategy t where
  edgePins := w.edgePins
  edgeWidth := w.edgeWidth
  openPosition := by
    obtain ⟨p,live,extra⟩ := w.openPosition
    exact ⟨p,live,fun u v sees => extra u v ((links u v).trans sees)⟩
  oppositePosition := by
    intro a wanted
    have previous : ¬ ShortCycles.Original h a := by
      obtain ⟨kind,u,v⟩ := a
      cases kind
      · exact wanted
      · change ¬ adjacent h u v = true
        rw [links]
        exact wanted
    obtain ⟨p,live,extra,other⟩ := w.oppositePosition a previous
    exact ⟨p,live,(fun u v sees => extra u v ((links u v).trans sees)),other⟩

def move_envelopes {g h t : ColourGraph} {strategy : Strategy g}
    (w : Envelopes strategy h) (links : ∀ u v, adjacent h u v = adjacent t u v) : Envelopes strategy t where
  source := move_witnesses w.source links
  added e allowed := by
    have before : eligible h e = true := by simpa only [eligible,links] using allowed
    exact move_witnesses (w.added e before) (same_adjacency_after_edge links e)

theorem local_tests_do_not_select {g h : ColourGraph} {strategy : Strategy g} (w : Envelopes strategy h) :
    selected h = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e found
  obtain ⟨_,_,strict,missing,rejected⟩ := mem_selected.mp found
  have available : eligible h e = true := by simp [eligible,strict,missing]
  have accepts := finish_accepts_locally (w.added e available)
  simp [EdgeClosure.refutesEdge,accepts] at rejected

private theorem empty_board {g h : ColourGraph} {strategy : Strategy g} (w : Envelopes strategy h) :
    EdgeClosure.facts h = board h := by
  simp [EdgeClosure.facts,EdgeClosure.equations,units,local_tests_do_not_select w]

private theorem local_board_accepts {g h : ColourGraph} {strategy : Strategy g} (w : Witnesses strategy h) :
    HornSAT.solve (board h) = true := by
  obtain ⟨p,pos,extra⟩ := w.openPosition
  exact (HornSAT.solve_eq_true_iff _).mpr ⟨board_horn h,model strategy w.edgePins p,
    local_board_model strategy (w.edgeWidth.trans (by decide)) pos extra⟩

theorem local_run_fixed_at_start {g h : ColourGraph} {strategy : Strategy g} (w : Envelopes strategy h)
    (scope : Scoped h) : EdgeClosure.Saturation.run h = EdgeClosure.Saturation.start h := by
  let first := ColourApexFold.PairQuotient.normalize (EdgeClosure.Saturation.origin h)
  let mapped : Envelopes strategy first := move_envelopes w (fun u v => (normalized_profile scope u v).symm)
  have noneSelected : selected first = [] := local_tests_do_not_select mapped
  have accepts : HornSAT.solve (EdgeClosure.facts first) = true := by
    rw [empty_board mapped]
    exact local_board_accepts mapped.source
  have stable : EdgeClosure.Saturation.advance (EdgeClosure.Saturation.start h) =
      EdgeClosure.Saturation.start h := by
    change EdgeClosure.Saturation.step first = some first
    change (if HornSAT.solve (EdgeClosure.facts first) then
        if (selected first).isEmpty then some first else
          some (EdgeClosure.Saturation.reanchor first (transfer first (knownFacts (EdgeClosure.facts first))))
        else none) = some first
    simp [accepts,noneSelected]
  exact Function.iterate_fixed stable (EdgeClosure.Saturation.fuel h)

private theorem joint_terminal_pending {g h : ColourGraph} {strategy : Strategy g}
    (w : Witnesses strategy h) {cap : Nat} (free : ShortCycleFree h)
    (degree : ShortCycles.LargeDegree h cap) : Joint.solveGraph cap h = none := by
  have accept := finish_accepts_locally w
  have same := transfer_shape (g := h) (fun t known => finish_knows_only_original w (t := t) known)
  have ready := profile_preserves free degree same.1 same.2
  have pending := ShortCycles.three_port_terminal_stalls ready.1 ready.2
  simpa [Joint.solveGraph,Joint.reduce,accept] using pending

private theorem single_closure_pending {g h : ColourGraph} {strategy : Strategy g} (w : Envelopes strategy h)
    {cap : Nat} (free : ShortCycleFree h) (degree : ShortCycles.LargeDegree h cap) :
    EdgeClosure.solveGraph cap h = none := by
  have boardEq := empty_board w
  have accepts : HornSAT.solve (EdgeClosure.facts h) = true := by
    rw [boardEq]
    exact local_board_accepts w.source
  let small := transfer h (knownFacts (EdgeClosure.facts h))
  have smallLayout : small.1 = h.1.dedup ∧ ∀ u v, adjacent small u v = adjacent h u v := by
    apply transfer_shape
    intro t known
    rw [boardEq] at known
    exact board_knows_only_original w.source known
  have next := move_envelopes w (fun u v => (smallLayout.2 u v).symm)
  have geometry := profile_preserves free degree smallLayout.1 smallLayout.2
  have first : Joint.solveGraph cap small = none := joint_terminal_pending next.source geometry.1 geometry.2
  have fallback := joint_terminal_pending w.source free degree
  have quotient : EdgeClosure.reduce h = some small := by simp [EdgeClosure.reduce,accepts,small]
  simp only [EdgeClosure.solveGraph,EdgeClosure.solveReduced,quotient,Option.elim_some,first,Option.orElse_none,fallback]

theorem saturation_pending_from_envelope {g h : ColourGraph} {strategy : Strategy g}
    (w : Envelopes strategy h) {cap : Nat} (scope : Scoped h) (free : ShortCycleFree h)
    (degree : ShortCycles.LargeDegree h cap) : EdgeClosure.Saturation.solveGraph cap h = none := by
  let small := ColourApexFold.PairQuotient.normalize (EdgeClosure.Saturation.origin h)
  have links := normalized_profile scope
  let next := move_envelopes w (fun u v => (links u v).symm)
  have geometry := profile_preserves (h := small) free degree rfl links
  have first : Joint.solveGraph cap small = none := joint_terminal_pending next.source geometry.1 geometry.2
  have fallback := single_closure_pending w free degree
  have readRun := local_run_fixed_at_start w scope
  have core : EdgeClosure.Saturation.solveCore cap h = none := by
    rw [EdgeClosure.Saturation.solveCore,EdgeClosure.Saturation.run_cached_eq,readRun]
    exact first
  simp only [EdgeClosure.Saturation.solveGraph,core,Option.orElse_none,fallback]

theorem local_strategy_leaves_raw_pending {g : ColourGraph} (strategy : Strategy g)
    (seed : SeedOptions strategy) {cap : Nat} (scope : Scoped g) (free : ShortCycleFree g)
    (degree : ShortCycles.LargeDegree g cap) (incident : Incident g) :
    EdgeClosure.Saturation.solveCNF cap (rawColourQuery g) = none := by
  let decoded : ColourGraph := (g.1.dedup,g.2)
  have links (u v : Nat) : adjacent g u v = adjacent decoded u v := rfl
  let w := move_envelopes (build_envelopes seed) links
  have read : readColourGraph (paritySource (rawColourQuery g)) = some decoded := by
    rw [raw_colour_source_exact incident,read_colour_recovers scope free.noLoop]
  have newScope : Scoped decoded := by
    intro e used
    obtain ⟨a,b⟩ := scope e used
    exact ⟨List.mem_dedup.mpr a,List.mem_dedup.mpr b⟩
  have geometry := profile_preserves (h := decoded) free degree rfl (fun u v => (links u v).symm)
  have pending := saturation_pending_from_envelope w newScope geometry.1 geometry.2
  simp only [EdgeClosure.Saturation.solveCNF,read,Option.bind_some,pending]

theorem uncolourable_local_strategy_is_undecided {g : ColourGraph} (strategy : Strategy g)
    (seed : SeedOptions strategy) {cap : Nat} (scope : Scoped g) (free : ShortCycleFree g)
    (degree : ShortCycles.LargeDegree g cap) (incident : Incident g) (uncolourable : ¬ ColourApexFold.Colourable g 3) :
    (¬ (rawColourQuery g).Satisfiable) ∧ EdgeClosure.Saturation.solveCNF cap (rawColourQuery g) = none :=
  ⟨fun sat => uncolourable ((colour_query_exact scope free.noLoop).mp ((raw_colour_query_exact g).mp sat)),
    local_strategy_leaves_raw_pending strategy seed scope free degree incident⟩

#print axioms local_board_model
#print axioms trial_accepts_locally
#print axioms local_compiled_model
#print axioms rounds_only_original
#print axioms finish_accepts_locally
#print axioms finish_knows_only_original
#print axioms board_knows_only_original
#print axioms local_tests_do_not_select
#print axioms local_run_fixed_at_start
#print axioms saturation_pending_from_envelope
#print axioms local_strategy_leaves_raw_pending
#print axioms uncolourable_local_strategy_is_undecided
#print axioms strategy_colours_small_graph

end

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions
