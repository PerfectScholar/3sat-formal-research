import ResidualSeedAutarkyCompactBoundaryTablesSolve
import ResidualProbeSharedSeedPairCoverEliminatePolarity
import ResidualBinaryTorsoPathCycle

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity

open Cslib.Logic.PL
open TwoTerminal (Names)
open GuardedRegions (collectAll)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

set_option maxRecDepth 21500
set_option maxHeartbeats 4300000

def gather (q : Query) (parts : List Names) : Option (List Tile) :=
  if (scopes q parts).all (fun s => decide (s.length ≤ 3)) then
    (collectAll (parts.map (region q))).map (assembled q)
  else none

def build (f : CNF Nat) : Option (List Tile) :=
  let q := (f,Symbolic.repeated f)
  gather q (regions q)

def evaluation (boxes : List Tile) (v : Nat) : Option Bool :=
  let reduced := CoverEliminate.Polarity.compress (network boxes v)
  (order (CoverEliminate.Scope.erase reduced)).bind fun ps => CoverEliminate.Order.answer 0 3 ps reduced

/-- Apply safe polarities before looking for an elimination order for the query. -/
def probe (f : CNF Nat) (v : Nat) : Option Bool :=
  (build f).bind fun boxes => evaluation boxes v

theorem build_exact {f : CNF Nat} {boxes : List Tile} (ready : build f = some boxes) (v : Nat) :
    CoverEliminate.Polarity.Bounded (network boxes v) ∧
    (CoverEliminate.Within 0 (network boxes v) ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true) := by
  let q : Query := (f,Symbolic.repeated f)
  change gather q (regions q) = some boxes at ready
  unfold gather at ready
  split at ready
  · rename_i fits
    obtain ⟨rs,made,rfl⟩ := Option.map_eq_some_iff.mp ready
    have test : ∀ s ∈ scopes q (regions q),s.length ≤ 3 :=
      fun s hs => of_decide_eq_true (List.all_eq_true.mp fits s hs)
    have guardSize (r : Clause Nat) (hr : r ∈ guard q) : (clauseNames r).length ≤ 3 :=
      test _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr)))
    refine ⟨?_,network_exact guardSize made v⟩
    intro t ht
    apply test
    rw [← shape_same q (regions q) made v]
    exact List.mem_map_of_mem ht
  · contradiction

theorem evaluation_exact {boxes : List Tile} {v : Nat} {b : Bool}
    (small : CoverEliminate.Polarity.Bounded (network boxes v))
    (ready : evaluation boxes v = some b) :
    b = true ↔ CoverEliminate.Within 0 (network boxes v) := by
  unfold evaluation at ready
  obtain ⟨ps,_,done⟩ := Option.bind_eq_some_iff.mp ready
  exact (CoverEliminate.Order.answer_exact done).trans (CoverEliminate.Polarity.compress_exact small)

theorem probe_exact {f : CNF Nat} {v : Nat} {b : Bool} (ready : probe f v = some b) :
    b = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
  obtain ⟨boxes,built,answer⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨small,exactly⟩ := build_exact built v
  exact (evaluation_exact small answer).trans exactly

def sat (f : CNF Nat) : Option Bool := probe f (BinaryTorsoPath.Cycle.fresh f)

theorem sat_exact {f : CNF Nat} {b : Bool} (ready : sat f = some b) :
    b = true ↔ f.Satisfiable := by
  rw [probe_exact ready]
  constructor
  · rintro ⟨a,model,_⟩
    exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    let v := BinaryTorsoPath.Cycle.fresh f
    let changed := Function.update a v true
    have same : ∀ x ∈ f.vars,changed x = a x := by
      intro x hx
      apply Function.update_of_ne
      intro eq
      apply BinaryTorsoPath.Cycle.fresh_absent f
      change v ∈ f.vars
      simpa only [← eq] using hx
    exact ⟨changed,(CNF.eval_congr same).trans model,Function.update_self _ _ _⟩

#print axioms build_exact
#print axioms evaluation_exact
#print axioms probe_exact
#print axioms sat_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity
