import ResidualColourNeighbourhoodBoundaryNAEFanoContract

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient (Triple)

set_option maxRecDepth 19000
set_option maxHeartbeats 4000000

def reverseTail (t : Triple) : Triple := (t.1,t.2.2,t.2.1)

def turns (r : Row) : List Triple := Quotient.views r ++ (Quotient.views r).map reverseTail

def allTurns (f : Formula) : List Triple := f.flatMap turns

def seed (t : Triple) : Bool := (t.1.2 != t.2.1.2) && (t.1.2 != t.2.2.2)

def seeds (f : Formula) : List Triple := (allTurns f).filter seed

def portMatch (u v : Nat) (t : Triple) : Bool :=
  ((t.2.1.1 == u) && (t.2.2.1 == v)) &&
    ((t.1.2 == t.2.1.2) && (t.1.2 == t.2.2.2))

def portChoices (f : Formula) (u v : Nat) : List Nat :=
  ((allTurns f).filter (portMatch u v)).map (fun t => t.1.1)

def innerFrom (t u : Triple) : Inner := (t.2.1.1,u.2.1.1,u.2.2.1,t.2.2.1)

def paired (f : Formula) (t u : Triple) : List Site :=
  if t.1.1 == u.1.1 then
    let i := innerFrom t u
    (portChoices f i.1 i.2.1).flatMap (fun l =>
      (portChoices f i.1 i.2.2.1).map (fun r => ((l,r,t.1.1),i)))
  else []

def candidates (f : Formula) : List Site :=
  (seeds f).flatMap (fun t => (seeds f).flatMap (paired f t))

def pick (f : Formula) : Option Site := (candidates f).find? (ready f)

def step (f : Formula) : Formula := (pick f).elim f (contract f)

def close (f : Formula) : Formula := step^[f.length] f

theorem picked_ready {f : Formula} {s : Site} (picked : pick f = some s) :
    ready f s = true := List.find?_some picked

theorem step_sat (f : Formula) : (step f).NAESatisfiable ↔ f.NAESatisfiable := by
  cases hit : pick f with
  | none => simp [step,hit]
  | some s => simpa [step,hit] using contract_sat (picked_ready hit)

theorem step_strict {f : Formula} {s : Site} (found : pick f = some s) :
    (step f).length < f.length := by
  simpa [step,found] using strict (picked_ready found)

theorem rounds_sat (k : Nat) (f : Formula) :
    (step^[k] f).NAESatisfiable ↔ f.NAESatisfiable := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,ih,step_sat]

theorem close_sat (f : Formula) : (close f).NAESatisfiable ↔ f.NAESatisfiable := rounds_sat _ _

theorem rounds_terminal (k : Nat) (f : Formula) (bound : f.length ≤ k) :
    pick (step^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    have empty : f = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    subst f
    rfl
  | succ k ih =>
    cases hit : pick f with
    | none =>
      have fixed : step f = f := by simp [step,hit]
      simpa only [Function.iterate_fixed fixed] using hit
    | some s =>
      rw [Function.iterate_succ_apply]
      exact ih _ (Nat.le_of_lt_succ ((step_strict hit).trans_le bound))

theorem close_terminal (f : Formula) : pick (close f) = none := rounds_terminal _ _ le_rfl

theorem close_fixed (f : Formula) : close (close f) = close f := by
  have fixed : step (close f) = close f := by simp [step,close_terminal]
  exact Function.iterate_fixed fixed _

theorem pick_if_candidate {f : Formula} {s : Site} (listed : s ∈ candidates f)
    (available : ready f s = true) : ∃ t, pick f = some t := by
  cases eq : pick f with
  | none => exact False.elim (by simpa [available] using (List.find?_eq_none.mp eq) _ listed)
  | some t => exact ⟨t,rfl⟩

#print axioms picked_ready
#print axioms step_strict
#print axioms close_sat
#print axioms close_terminal
#print axioms close_fixed
#print axioms pick_if_candidate

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract
