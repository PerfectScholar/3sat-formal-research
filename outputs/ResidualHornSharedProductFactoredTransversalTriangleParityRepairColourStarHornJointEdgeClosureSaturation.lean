import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointEdgeClosureNative
import ResidualColourPairQuotientNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Colourable)
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.PairQuotient (Feasible normalize normalize_exact normalize_edges pool_sublist)

set_option maxRecDepth 17000
set_option maxHeartbeats 1750000

/-- Keep the prior order on surviving names and store at most one edge per pair. -/
def reanchor (before quotient : ColourGraph) : ColourGraph :=
  normalize (before.1.filter quotient.1.contains,quotient.2)

def origin (g : ColourGraph) : ColourGraph := (g.1.dedup,g.2)

def start (g : ColourGraph) : Option ColourGraph := some (normalize (origin g))

def boardWith (p : ColourGraph × List Edge) : CNF Nat :=
  board p.1 ++ units (p.2.map (false,·))

def takeStep (p : ColourGraph × List Edge) (b : CNF Nat) : Option ColourGraph :=
  if HornSAT.solve b then
    if p.2.isEmpty then some p.1 else some (reanchor p.1 (transfer p.1 (knownFacts b)))
  else none

def step (g : ColourGraph) : Option ColourGraph :=
  let p := (g,selected g)
  takeStep p (boardWith p)

def advance (s : Option ColourGraph) : Option ColourGraph := s.bind step

def fuel (g : ColourGraph) : Nat := g.1.dedup.length+1

def rounds (g : ColourGraph) (n : Nat) : Option ColourGraph := advance^[n] (start g)

def run (g : ColourGraph) : Option ColourGraph := rounds g (fuel g)

/-- Once a pass leaves the graph unchanged, bypass all remaining graph probes. -/
def cacheStep (state : Bool × Option ColourGraph) : Bool × Option ColourGraph :=
  if state.1 then state else
    let next := advance state.2
    (next == state.2,next)

def cachedRounds (g : ColourGraph) (n : Nat) : Bool × Option ColourGraph :=
  cacheStep^[n] (false,start g)

def runCached (g : ColourGraph) : Option ColourGraph := (cachedRounds g (fuel g)).2

def solveCore (cap : Nat) (g : ColourGraph) : Option Bool :=
  (runCached g).elim (some false) (Joint.solveGraph cap)

def solveGraph (cap : Nat) (g : ColourGraph) : Option Bool :=
  (solveCore cap g).orElse (fun _ => EdgeClosure.solveGraph cap g)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraph cap)

private theorem representative_member {g : ColourGraph} {k : List Nat} {v : Nat} (hv : v ∈ g.1) :
    representative g k v ∈ g.1 := by
  unfold representative
  cases h : g.1.find? (fun u => k.contains (atom false u v)) with
  | none => exact hv
  | some u => exact List.mem_of_find?_eq_some h

theorem transfer_names_subset (g : ColourGraph) (k : List Nat) :
    (transfer g k).1 ⊆ g.1 := by
  intro v used
  obtain ⟨w,live,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact representative_member live

theorem reanchor_exact {g h : ColourGraph} (inside : h.1 ⊆ g.1) :
    Colourable (reanchor g h) 3 ↔ Colourable h 3 := by
  apply (normalize_exact (g.1.filter h.1.contains,h.2) 3).trans
  have same (u : Nat) : u ∈ g.1.filter h.1.contains ↔ u ∈ h.1 := by
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun live => ⟨inside live,live⟩⟩
  apply exists_congr
  intro c
  constructor <;> intro proper u hu v hv near
  · exact proper u ((same u).mpr hu) v ((same v).mpr hv) near
  · exact proper u ((same u).mp hu) v ((same v).mp hv) near

private theorem step_view (g : ColourGraph) :
    step g =
      if selected g = [] then if HornSAT.solve (facts g) then some g else none
      else (EdgeClosure.reduce g).map (reanchor g) := by
  change (if HornSAT.solve (facts g) then
      if (selected g).isEmpty then some g else some (reanchor g (transfer g (knownFacts (facts g))))
      else none) = _
  cases selected g <;> cases accepted : HornSAT.solve (facts g) <;>
    simp [accepted,EdgeClosure.reduce]

theorem step_exact {g : ColourGraph} (scope : Scoped g) :
    Feasible (step g) ↔ Colourable g 3 := by
  rw [step_view]
  split
  · cases solved : HornSAT.solve (facts g) with
    | true => simp [Feasible]
    | false =>
      have noneLeft : EdgeClosure.reduce g = none := by simp [EdgeClosure.reduce,solved]
      exact iff_of_false (by simp [Feasible]) (reduce_refutes scope noneLeft)
  · cases red : EdgeClosure.reduce g with
    | none => exact iff_of_false (by simp [Feasible]) (reduce_refutes scope red)
    | some h =>
      have inside : h.1 ⊆ g.1 := by
        simp only [EdgeClosure.reduce] at red
        split at red
        · obtain rfl := (Option.some.inj red).symm
          exact transfer_names_subset _ _
        · cases red
      exact (reanchor_exact inside).trans (reduce_exact scope red)

theorem step_cases {g h : ColourGraph} (unique : g.1.Nodup) (hit : step g = some h) :
    (h = g ∧ selected g = [] ∧ HornSAT.solve (facts g) = true) ∨
      (h.1.Sublist g.1 ∧ h.2.Sublist (ColourApexFold.PairQuotient.pool h.1) ∧ h.1.length < g.1.length) := by
  rw [step_view] at hit
  split at hit
  · rename_i empty
    cases solved : HornSAT.solve (facts g) with
    | false => simp [solved] at hit
    | true =>
      have same : some g = some h := by simpa [solved] using hit
      exact .inl ⟨(Option.some.inj same).symm,empty,rfl⟩
  · rename_i nonempty
    obtain ⟨q,raw,eq⟩ := Option.map_eq_some_iff.mp hit
    subst h
    have smaller : q.1.length < g.1.length := by
      obtain ⟨e,found⟩ := List.exists_mem_of_ne_nil _ nonempty
      simpa only [List.dedup_eq_self.mpr unique] using reduce_strict_size found raw
    have within : (g.1.filter q.1.contains) ⊆ q.1 :=
      fun _ used => List.contains_iff_mem.mp (List.mem_filter.mp used).2
    have limited := List.Nodup.length_le_of_subset (unique.filter q.1.contains) within
    exact .inr ⟨List.filter_sublist,normalize_edges _,limited.trans_lt smaller⟩

def Within (g : ColourGraph) (state : Option ColourGraph) : Prop :=
  ∀ h, state = some h →
    h.1.Sublist (origin g).1 ∧ h.2.Sublist (ColourApexFold.PairQuotient.pool h.1)

theorem rounds_within (g : ColourGraph) (n : Nat) : Within g (rounds g n) := by
  induction n with
  | zero =>
    intro h ready
    obtain rfl := Option.some.inj ready
    exact ⟨List.Sublist.refl _,normalize_edges _⟩
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply']
    change Within g (advance (rounds g n))
    intro h found
    cases prior : rounds g n with
    | none => simp [advance,prior] at found
    | some before =>
      have old := ih before prior
      have unique := old.1.nodup (List.nodup_dedup g.1)
      have made : step before = some h := by simpa [advance,prior] using found
      rcases step_cases unique made with ⟨rfl,_,_⟩ | ⟨names,edges,_⟩
      · exact old
      · exact ⟨names.trans old.1,edges⟩

theorem rounds_scoped {g h : ColourGraph} {n : Nat} (ready : rounds g n = some h) : Scoped h := by
  intro e used
  obtain ⟨a,b,_⟩ := ColourApexFold.PairQuotient.mem_pool.mp ((rounds_within g n h ready).2.subset used)
  exact ⟨a,b⟩

theorem rounds_exact (g : ColourGraph) (n : Nat) : Feasible (rounds g n) ↔ Colourable g 3 := by
  induction n with
  | zero =>
    apply (normalize_exact (origin g) 3).trans
    apply exists_congr
    intro c
    constructor <;> intro proper u hu v hv near
    · exact proper u (List.mem_dedup.mpr hu) v (List.mem_dedup.mpr hv) near
    · exact proper u (List.mem_dedup.mp hu) v (List.mem_dedup.mp hv) near
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply']
    change Feasible (advance (rounds g n)) ↔ Colourable g 3
    refine Iff.trans ?_ ih
    cases prev : rounds g n with
    | none => rfl
    | some h => exact step_exact (rounds_scoped prev)

private theorem stable_after (s : Option ColourGraph) (n : Nat)
    (budget : ∀ g,s = some g → g.1.Nodup ∧ g.1.length < n) :
    advance (advance^[n] s) = advance^[n] s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | none => rfl
    | some g => exact (Nat.not_lt_zero _ (budget g rfl).2).elim
  | succ n ih =>
    by_cases stable : advance s = s
    · rw [Function.iterate_fixed stable,stable]
    · rw [Function.iterate_succ_apply]
      apply ih
      intro h found
      cases s with
      | none => cases found
      | some before =>
        have old := budget before rfl
        rcases step_cases old.1 found with ⟨same,_,_⟩ | ⟨names,_,strict⟩
        · exact (stable (by rw [found,same])).elim
        · exact ⟨names.nodup old.1,by omega⟩

theorem run_fixed (g : ColourGraph) : advance (run g) = run g := by
  apply stable_after
  intro h found
  obtain rfl := Option.some.inj found
  exact ⟨List.nodup_dedup _,Nat.lt_succ_self _⟩

theorem run_exhausted {g h : ColourGraph} (ready : run g = some h) :
    selected h = [] ∧ HornSAT.solve (facts h) = true := by
  have stable := run_fixed g
  rw [ready] at stable
  have noDup := (rounds_within g (fuel g) h ready).1.nodup (List.nodup_dedup g.1)
  rcases step_cases noDup stable with ⟨_,empty,solved⟩ | ⟨_,_,strict⟩
  · exact ⟨empty,solved⟩
  · omega

theorem fixed_nonedges_survive {g h : ColourGraph} (ready : run g = some h) {e : Edge}
    (left : e.1 ∈ h.1) (right : e.2 ∈ h.1) (strict : e.1 < e.2)
    (missing : ColourApexFold.adjacent h e.1 e.2 = false) :
    HornSAT.solve (Joint.finish (closeEdge h e)) = true := by
  by_contra failed
  have rejected : refutesEdge h e = true := by
    simp [refutesEdge,Bool.eq_false_iff.mpr failed]
  have selectedNow : e ∈ selected h := mem_selected.mpr ⟨left,right,strict,missing,rejected⟩
  rw [(run_exhausted ready).1] at selectedNow
  exact List.not_mem_nil selectedNow

theorem run_exact (g : ColourGraph) : Feasible (run g) ↔ Colourable g 3 :=
  rounds_exact g (fuel g)

theorem cache_skips_fixed (s : Option ColourGraph) : cacheStep (true,s) = (true,s) := rfl

private theorem cache_step_spec (s : Bool × Option ColourGraph)
    (known : s.1 = true → advance s.2 = s.2) :
    (cacheStep s).2 = advance s.2 ∧ ((cacheStep s).1 = true → advance (cacheStep s).2 = (cacheStep s).2) := by
  obtain ⟨flag,current⟩ := s
  cases flag with
  | false =>
    refine ⟨rfl,?_⟩
    intro stable
    have eq : advance current = current := beq_iff_eq.mp stable
    exact congrArg advance eq
  | true => exact ⟨(known rfl).symm,known⟩

theorem cached_rounds_spec (g : ColourGraph) (n : Nat) :
    (cachedRounds g n).2 = rounds g n ∧
      ((cachedRounds g n).1 = true → advance (cachedRounds g n).2 = (cachedRounds g n).2) := by
  induction n with
  | zero => exact ⟨rfl,fun flag => Bool.noConfusion flag⟩
  | succ n ih =>
    rw [cachedRounds,rounds,Function.iterate_succ_apply',Function.iterate_succ_apply']
    have spec := cache_step_spec (cachedRounds g n) ih.2
    exact ⟨spec.1.trans (congrArg advance ih.1),spec.2⟩

theorem run_cached_eq (g : ColourGraph) : runCached g = run g := (cached_rounds_spec g (fuel g)).1

theorem solve_core_exact (cap : Nat) {g : ColourGraph} {b : Bool}
    (hit : solveCore cap g = some b) : b = true ↔ Colourable g 3 := by
  rw [solveCore,run_cached_eq] at hit
  cases reduction : run g with
  | none =>
    have value : b = false := (Option.some.inj (by simpa [reduction] using hit)).symm
    have exactRun := run_exact g
    rw [reduction] at exactRun
    rw [value]
    exact (iff_of_false Bool.false_ne_true (by simp [Feasible])).trans exactRun
  | some h =>
    have exactRun := run_exact g
    rw [reduction] at exactRun
    exact (Joint.solve_graph_exact cap (rounds_scoped (n := fuel g) reduction)
      (by simpa [reduction] using hit)).trans exactRun

theorem solve_graph_exact (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (hit : solveGraph cap g = some b) : b = true ↔ Colourable g 3 := by
  unfold solveGraph at hit
  cases first : solveCore cap g with
  | none => exact EdgeClosure.solve_graph_exact cap scope (by simpa [first] using hit)
  | some v => exact solve_core_exact cap (by simpa [first] using hit)

theorem solve_graph_keeps_answer (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (hit : EdgeClosure.solveGraph cap g = some b) : solveGraph cap g = some b := by
  unfold solveGraph
  cases first : solveCore cap g with
  | none => simpa only [Option.orElse_none] using hit
  | some v =>
    have agrees : v = b := Bool.eq_iff_iff.mpr
      ((solve_core_exact cap first).trans (EdgeClosure.solve_graph_exact cap scope hit).symm)
    simp [agrees]

theorem solve_cnf_exact (cap : Nat) {f : CNF Nat} {b : Bool}
    (hit : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,checked⟩ := Option.bind_eq_some_iff.mp hit
  exact (solve_graph_exact cap (read_colour_checked read).2.1 checked).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation
