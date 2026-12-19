import ResidualColourNeighbourhoodBoundaryNAEThreeBoundaryBudget

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources resources_encoded_size)

set_option maxRecDepth 19800
set_option maxHeartbeats 4700000

def extensions (f : Formula) (p : Nat × Nat) : List Pins :=
  ((f.distinctVars.filter fun z => decide (p.2 < z)).map fun z => (p.1,p.2,z))

def triples (f : Formula) : List Pins := (TwoBoundary.pairs f).flatMap (extensions f)

theorem triples_live {f : Formula} {p : Pins} (listed : p ∈ triples f) : names p ⊆ f.vars := by
  obtain ⟨xy,base,extra⟩ := List.mem_flatMap.mp listed
  have inside := TwoBoundary.pairs_live base
  obtain ⟨z,choice,rfl⟩ := List.mem_map.mp extra
  have last := CNF.mem_distinctVars.mp (List.mem_filter.mp choice).1
  intro v h
  rcases (by simpa [names] using h : v = xy.1 ∨ v = xy.2 ∨ v = z) with rfl | rfl | rfl
  exacts [inside.1,inside.2,last]

def peel (f : Formula) : Option Formula := (triples f).findSome? (fun p => inspect (f,p))

theorem peel_cases {f g : Formula} (found : peel f = some g) :
    ∃ p ∈ triples f, inspect (f,p) = some g := List.exists_of_findSome?_eq_some found

def advance (f : Formula) : Option Formula := (TwoBoundary.advance f).orElse (fun _ => peel f)
def step (f : Formula) : Formula := (advance f).getD f

def run (f : Formula) : Nat → Formula
  | 0 => f
  | k+1 => match advance f with
    | none => f
    | some g => run g k

def close (f : Formula) : Formula := run f (ParityClosure.measure f)

theorem advance_cases {f g : Formula} (hit : advance f = some g) :
    TwoBoundary.advance f = some g ∨ ∃ p ∈ triples f, inspect (f,p) = some g := by
  cases first : TwoBoundary.advance f with
  | none => exact .inr (peel_cases (by simpa [advance,first] using hit))
  | some t =>
    have equal : t = g := by simpa [advance,first] using hit
    exact .inl (congrArg some equal)

theorem advance_sat {f g : Formula} (hit : advance f = some g) : g.NAESatisfiable ↔ f.NAESatisfiable := by
  rcases advance_cases hit with old | ⟨_,_,fresh⟩
  · exact TwoBoundary.advance_sat old
  · exact inspect_sat fresh

theorem advance_resources {f g : Formula} (hit : advance f = some g) : Resources f g := by
  rcases advance_cases hit with old | ⟨_,listed,found⟩
  · exact TwoBoundary.advance_resources old
  · exact inspect_resources found (triples_live listed)

theorem advance_strict {f g : Formula} (hit : advance f = some g) :
    ParityClosure.measure g < ParityClosure.measure f := by
  rcases advance_cases hit with old | ⟨_,listed,found⟩
  · exact TwoBoundary.advance_strict old
  · exact inspect_strict found (triples_live listed)

theorem run_agrees (k : Nat) (f : Formula) : run f k = step^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    cases hit : advance f with
    | none =>
      have fixed : step f = f := by simp [step,hit]
      simp [run,hit,Function.iterate_fixed fixed]
    | some g =>
      rw [Function.iterate_succ_apply]
      simpa only [run,step,hit,Option.getD_some] using ih g

theorem run_sat (k : Nat) (f : Formula) : (run f k).NAESatisfiable ↔ f.NAESatisfiable := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    cases hit : advance f with
    | none => simp [run,hit]
    | some g => simpa [run,hit,ih] using advance_sat hit

theorem close_sat (f : Formula) : (close f).NAESatisfiable ↔ f.NAESatisfiable := run_sat _ _

theorem run_terminal (k : Nat) (f : Formula) (enough : ParityClosure.measure f ≤ k) :
    advance (run f k) = none := by
  induction k generalizing f with
  | zero =>
    have size : f.length = 0 := by unfold ParityClosure.measure at enough; omega
    obtain rfl := List.length_eq_zero_iff.mp size
    rfl
  | succ k ih =>
    cases hit : advance f with
    | none => simp [run,hit]
    | some g => simpa only [run,hit] using ih g (Nat.le_of_lt_succ ((advance_strict hit).trans_le enough))

theorem close_terminal (f : Formula) :
    TwoBoundary.advance (close f) = none ∧ ∀ p ∈ triples (close f), inspect (close f,p) = none := by
  have stop := run_terminal (ParityClosure.measure f) f le_rfl
  change (TwoBoundary.advance (close f)).orElse (fun _ => peel (close f)) = none at stop
  cases hit : TwoBoundary.advance (close f) with
  | some g => simp [hit] at stop
  | none =>
    have done : peel (close f) = none := by simpa [hit] using stop
    exact ⟨rfl,List.findSome?_eq_none_iff.mp done⟩

theorem rounds_resources (k : Nat) (f : Formula) : Resources f (step^[k] f) := by
  induction k generalizing f with
  | zero => exact ⟨le_rfl,le_rfl,fun _ h => h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases hit : advance f with
    | none => simpa [step,hit] using ih f
    | some g =>
      have first := advance_resources hit
      have next := ih g
      have chain : Resources f (step^[k] g) := ⟨next.rows.trans first.rows,next.literals.trans first.literals,
        fun _ used => first.names (next.names used)⟩
      simpa only [step,hit,Option.getD_some] using chain

theorem rounds_storage (f : Formula) (k : Nat) :
    (encCNF (step^[k] f)).length ≤ LinearWires.FanoBoundary.storage f :=
  resources_encoded_size (rounds_resources k f)

#print axioms advance_sat
#print axioms advance_strict
#print axioms run_agrees
#print axioms close_sat
#print axioms close_terminal
#print axioms rounds_storage

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary

