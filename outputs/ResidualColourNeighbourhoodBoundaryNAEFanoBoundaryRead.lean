import ResidualColourNeighbourhoodBoundaryNAEFanoBoundary

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoBoundary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient (Triple)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources resources_encoded_size)

set_option maxRecDepth 19000
set_option maxHeartbeats 5000000

abbrev Catalog := List Triple
abbrev Pairing := Catalog × Triple × Triple

def named (t : Triple) : RowKey := (t.1.1,t.2.1.1,t.2.2.1)

def hasTail (u v : Nat) (t : Triple) : Bool := (t.2.1.1 == u) && (t.2.2.1 == v)

def choices (vs : Catalog) (u v : Nat) : List Nat :=
  (vs.filter (hasTail u v)).map (fun t => t.1.1)

def possibleSites (vs : Catalog) (t u : Triple) : List Site :=
  if t.1.1 == u.1.1 then
    let i := FanoContract.innerFrom t u
    if (FanoContract.privateNames ((0,0,0),i)).dedup.length == 4 then
      (choices vs i.1 i.2.1).flatMap (fun l => (choices vs i.1 i.2.2.1).map (fun r => ((l,r,t.1.1),i)))
    else []
  else []

def siteCatalog (vs : Catalog) : List Site :=
  vs.flatMap (fun t => vs.flatMap (possibleSites vs t))

def flags (t : Triple) : List Bool := [t.1.2 != t.2.1.2,t.1.2 != t.2.2.2]

def readFlags (vs : Catalog) (s : Site) (e : RowKey) : List Bool :=
  ((vs.find? (fun t => named t == rowNames s e)).elim [false,false] flags)

def readPacket (vs : Catalog) (s : Site) : Packet :=
  (s,keys.flatMap (readFlags vs s))

def candidates (f : Formula) : List Packet :=
  let vs := FanoContract.allTurns f
  (siteCatalog vs).map (readPacket vs)

/-- Check strict descent and the encoded resource invariant before accepting a replacement. -/
def admissible (f : Formula) (p : Packet) : Bool :=
  let g := contract f p
  ready f p && decide (g.length < f.length) && decide (g.vars.length ≤ f.vars.length) &&
    g.vars.all (fun x => f.vars.contains x)

def pick (f : Formula) : Option Packet := (candidates f).find? (admissible f)
def step (f : Formula) : Formula := (pick f).elim f (contract f)

def run (f : Formula) : Nat → Formula
  | 0 => f
  | k+1 => match pick f with
    | none => f
    | some p => run (contract f p) k

def close (f : Formula) : Formula := run f f.length

theorem run_agrees (k : Nat) (f : Formula) : run f k = step^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    cases hit : pick f with
    | none =>
      have fixed : step f = f := by simp [step,hit]
      simp [run,hit,Function.iterate_fixed fixed]
    | some p =>
      rw [Function.iterate_succ_apply]
      simpa only [run,hit,step,Option.elim_some] using ih (contract f p)

theorem close_agrees (f : Formula) : close f = step^[f.length] f := run_agrees _ _

theorem admitted {f : Formula} {p : Packet} (ok : admissible f p = true) :
    ready f p = true ∧ (contract f p).length < f.length ∧ Resources f (contract f p) := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨safe,rows⟩,lits⟩,supported⟩ := ok
  exact ⟨safe,rows,⟨rows.le,lits,fun x used => List.contains_iff_mem.mp (List.all_eq_true.mp supported x used)⟩⟩

theorem step_sat (f : Formula) : (step f).NAESatisfiable ↔ f.NAESatisfiable := by
  cases hit : pick f with
  | none => simp [step,hit]
  | some p => simpa [step,hit] using contract_sat (admitted (List.find?_some hit)).1

theorem step_strict {f : Formula} {p : Packet} (hit : pick f = some p) : (step f).length < f.length := by
  simpa [step,hit] using (admitted (List.find?_some hit)).2.1

theorem step_resources (f : Formula) : Resources f (step f) := by
  cases hit : pick f with
  | none =>
    rw [step,hit]
    exact ⟨le_rfl,le_rfl,fun _ used => used⟩
  | some p => simpa [step,hit] using (admitted (List.find?_some hit)).2.2

theorem rounds_sat (k : Nat) (f : Formula) :
    (step^[k] f).NAESatisfiable ↔ f.NAESatisfiable := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,ih,step_sat]

theorem close_sat (f : Formula) : (close f).NAESatisfiable ↔ f.NAESatisfiable := by
  rw [close_agrees]
  exact rounds_sat _ _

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
    | some p =>
      rw [Function.iterate_succ_apply]
      exact ih _ (Nat.le_of_lt_succ ((step_strict hit).trans_le bound))

theorem close_terminal (f : Formula) : pick (close f) = none := by
  rw [close_agrees]
  exact rounds_terminal _ _ le_rfl

theorem rounds_resources (k : Nat) (f : Formula) : Resources f (step^[k] f) := by
  induction k generalizing f with
  | zero => exact ⟨le_rfl,le_rfl,fun _ used => used⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have first := step_resources f
    have tail := ih (step f)
    exact ⟨tail.rows.trans first.rows,tail.literals.trans first.literals,
      fun _ used => first.names (tail.names used)⟩

def storage (f : Formula) : Nat :=
  (encCNF f).length + (2 * (4 * (encCNF f).length + 5)) * (encCNF f).length

theorem rounds_storage (f : Formula) (k : Nat) : (encCNF (step^[k] f)).length ≤ storage f :=
  resources_encoded_size (rounds_resources k f)

#print axioms admitted
#print axioms run_agrees
#print axioms close_sat
#print axioms close_terminal
#print axioms rounds_storage

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoBoundary
