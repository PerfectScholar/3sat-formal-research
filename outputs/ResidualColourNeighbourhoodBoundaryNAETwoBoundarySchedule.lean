import ResidualColourNeighbourhoodBoundaryNAETwoBoundaryRun

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.BinaryTorsoPath.TwoCut (Pins candidates)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources resources_encoded_size)

set_option maxRecDepth 19800
set_option maxHeartbeats 4700000

def ordered (p : Pins) : Bool := decide (p.1 < p.2)

def pairs (f : Formula) : List Pins := (candidates f).filter ordered

theorem pairs_live {f : Formula} {p : Pins} (inList : p ∈ pairs f) : p.1 ∈ f.vars ∧ p.2 ∈ f.vars := by
  obtain ⟨x,first,rest⟩ := List.mem_flatMap.mp (List.mem_filter.mp inList).1
  obtain ⟨y,second,rfl⟩ := List.mem_map.mp rest
  exact ⟨CNF.mem_distinctVars.mp first,CNF.mem_distinctVars.mp second⟩

def peel (f : Formula) : Option Formula := (pairs f).findSome? (fun p => inspect (f,p))

theorem peel_cases {f g : Formula} (found : peel f = some g) :
    ∃ p ∈ pairs f, inspect (f,p) = some g := List.exists_of_findSome?_eq_some found

def advance (f : Formula) : Option Formula := (OneBoundary.advance f).orElse (fun _ => peel f)
def step (f : Formula) : Formula := (advance f).getD f

def run (f : Formula) : Nat → Formula
  | 0 => f
  | k+1 => match advance f with
    | none => f
    | some g => run g k

def close (f : Formula) : Formula := run f (ParityClosure.measure f)

theorem advance_cases {f g : Formula} (hit : advance f = some g) :
    OneBoundary.advance f = some g ∨ ∃ p ∈ pairs f, inspect (f,p) = some g := by
  cases first : OneBoundary.advance f with
  | none => exact .inr (peel_cases (by simpa [advance,first] using hit))
  | some t =>
    have equal : t = g := by simpa [advance,first] using hit
    exact .inl (congrArg some equal)

theorem advance_sat {f g : Formula} (hit : advance f = some g) : g.NAESatisfiable ↔ f.NAESatisfiable := by
  rcases advance_cases hit with old | ⟨_,_,fresh⟩
  · exact OneBoundary.advance_sat old
  · exact inspect_sat fresh

theorem advance_resources {f g : Formula} (hit : advance f = some g) : Resources f g := by
  rcases advance_cases hit with old | ⟨_,listed,found⟩
  · exact OneBoundary.advance_resources old
  · exact inspect_resources found (pairs_live listed).1 (pairs_live listed).2

theorem advance_strict {f g : Formula} (hit : advance f = some g) :
    ParityClosure.measure g < ParityClosure.measure f := by
  rcases advance_cases hit with old | ⟨_,listed,found⟩
  · exact OneBoundary.advance_strict old
  · exact inspect_strict found (pairs_live listed).1 (pairs_live listed).2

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
    OneBoundary.advance (close f) = none ∧ ∀ p ∈ pairs (close f), inspect (close f,p) = none := by
  have stop := run_terminal (ParityClosure.measure f) f le_rfl
  change (OneBoundary.advance (close f)).orElse (fun _ => peel (close f)) = none at stop
  cases hit : OneBoundary.advance (close f) with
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

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary
