import ResidualBorrowedIndependentBlockSolver
import ResidualScopeGuardImplicationTable

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open scoped List

set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

abbrev Entry := Nat × Rows
abbrev Catalog := List Entry
abbrev Graph := GuardImplicationTable.Graph
abbrev Context := Rows × (Catalog × Graph)

def tag (v : Nat) : Literal Nat := (v,false)

def catalog (f : Rows) : Catalog := (pivots f).map fun v => (v,localProjection f v)

def thinRow (r : Clause') : Bool := decide (r.length ≤ 3)

def coveredBy (r s : Clause') : Bool := thinRow s && CNF.Sparsification.subclause s r

def lends (x y : Entry) : Bool :=
  x.2.any fun r => !thinRow r && y.2.any (coveredBy r)

def link (f : Rows) (x y : Entry) : Bool :=
  (x.1 != y.1) && separated f x.1 y.1 && lends x y

def neighbors (f : Rows) (c : Catalog) (x : Entry) : Clause' :=
  (c.filter (link f x)).map fun y => tag y.1

def makeGraph (f : Rows) (c : Catalog) : Graph :=
  (c.map fun x => tag x.1,c.map fun x => (tag x.1,neighbors f c x))

def prepare (f : Rows) : Context :=
  let c := catalog f
  (f,c,makeGraph f c)

def selected (p : Context) (seed : Nat) : Catalog :=
  let reached := GuardImplicationTable.reachable p.2.2 (tag seed)
  p.2.1.filter fun e => reached.contains (tag e.1)

def selectedNames (p : Context) (seed : Nat) : List Nat := (selected p seed).map Prod.fst

def cachedJoined (f : Rows) (es : Catalog) : Rows :=
  outside f (es.map Prod.fst) ++ es.flatMap Prod.snd

def cachedCandidate (f : Rows) (es : Catalog) : Rows := tidy (cachedJoined f es)

def accepts (f : Rows) (es : Catalog) : Bool :=
  decide (3 ≤ es.length) && eligibleBlock f (es.map Prod.fst)

def attemptCached (f : Rows) (es : Catalog) : Option Rows :=
  if accepts f es then
    let g := cachedCandidate f es
    if narrow g && decide (g.length ≤ f.length) then some g else none
  else none

def offer (p : Context) (seed : Nat) : Option Rows := attemptCached p.1 (selected p seed)

def scan (p : Context) : Option Rows := (p.2.1.map Prod.fst).findSome? (offer p)

def nextLinked (f : Rows) : Option Rows := scan (prepare f)

theorem lender_exact (x y : Entry) :
    lends x y = true ↔ ∃ r ∈ x.2, 3 < r.length ∧
      ∃ s ∈ y.2, s.length ≤ 3 ∧ s ⊆ r := by
  have asList (s r : Clause') : s.toFinset ⊆ r.toFinset ↔ s ⊆ r := by
    constructor
    · exact fun h _ used => List.mem_toFinset.mp (h (List.mem_toFinset.mpr used))
    · exact fun h _ used => List.mem_toFinset.mpr (h (List.mem_toFinset.mp used))
  simp only [lends,List.any_eq_true,Bool.and_eq_true_iff,coveredBy,thinRow,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,CNF.Sparsification.subclause_eq_true_iff,asList,not_le]

theorem link_exact (f : Rows) (x y : Entry) : link f x y = true ↔
    x.1 ≠ y.1 ∧ separated f x.1 y.1 = true ∧ lends x y = true := by
  simp [link,and_assoc]

theorem catalog_lookup {f : Rows} {e : Entry} (used : e ∈ catalog f) :
    e.1 ∈ f.vars ∧ e.2 = localProjection f e.1 := by
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp used
  exact ⟨by simpa [pivots] using h,rfl⟩

theorem catalog_size (f : Rows) : ((catalog f).flatMap Prod.snd).length ≤
    (pivots f).length * (f.length * f.length) := by
  have count (vs : List Nat) :
      (vs.flatMap (localProjection f)).length ≤ vs.length * (f.length * f.length) := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      have b : (affected f v).length ≤ f.length := List.length_filter_le ..
      have n := (local_projection_size f v).trans (Nat.mul_le_mul b b)
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,
        Nat.add_comm,localProjection] using Nat.add_le_add n ih
  simpa [catalog,List.flatMap_map,Function.comp_def] using count (pivots f)

private theorem gather_correct {f : Rows} {es : Catalog} (sound : es ⊆ catalog f) :
    es.flatMap Prod.snd = (es.map Prod.fst).flatMap (localProjection f) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons,List.map_cons]
    rw [(catalog_lookup (sound List.mem_cons_self)).2,ih (fun _ h => sound (List.mem_cons_of_mem _ h))]

theorem cached_candidate_exact {f : Rows} {es : Catalog} (sound : es ⊆ catalog f) :
    cachedCandidate f es = blockCandidate f (es.map Prod.fst) := by
  rw [cachedCandidate,cachedJoined,blockCandidate,joinedRows,gather_correct sound]

theorem cached_attempt_exact {f : Rows} {es : Catalog} (sound : es ⊆ catalog f) :
    attemptCached f es = if 3 ≤ es.length then attemptBlock f (es.map Prod.fst) else none := by
  by_cases enough : 3 ≤ es.length
  · simp [attemptCached,accepts,attemptBlock,enough,cached_candidate_exact sound]
  · simp [attemptCached,accepts,enough]

theorem offer_uses_block (f : Rows) (seed : Nat) :
    offer (prepare f) seed = if 3 ≤ (selectedNames (prepare f) seed).length then
      attemptBlock f (selectedNames (prepare f) seed) else none := by
  have sound : selected (prepare f) seed ⊆ catalog f := by
    intro e h
    unfold selected prepare at h
    exact (List.mem_filter.mp h).1
  change attemptCached f (selected (prepare f) seed) = _
  simpa only [selectedNames,List.length_map] using cached_attempt_exact sound

theorem next_linked_hit {f g : Rows} (hit : nextLinked f = some g) :
    ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  obtain ⟨_,seed,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  rw [offer_uses_block] at found
  split at found
  next h => exact ⟨_,h,found⟩
  next => contradiction

theorem next_linked_none_exact (f : Rows) :
    nextLinked f = none ↔ ∀ seed ∈ f.vars, offer (prepare f) seed = none := by
  simp [nextLinked,scan,prepare,catalog,pivots,List.findSome?_eq_none_iff]

#print axioms lender_exact
#print axioms link_exact
#print axioms catalog_lookup
#print axioms catalog_size
#print axioms cached_candidate_exact
#print axioms cached_attempt_exact
#print axioms offer_uses_block
#print axioms next_linked_hit
#print axioms next_linked_none_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph
