import ResidualColourNeighbourhoodBoundaryNAEParityClosure

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ParityClosure

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources resources_encoded_size)

set_option maxRecDepth 19000
set_option maxHeartbeats 4200000

def applySite (f : Formula) (p : FanoBoundary.Packet) : Formula :=
  if FanoBoundary.admissible f p then FanoBoundary.contract f p else f

def siteSweep (f : Formula) : Formula := (FanoBoundary.candidates f).foldl applySite f

private theorem apply_resources (f : Formula) (p : FanoBoundary.Packet) : Resources f (applySite f p) := by
  cases h : FanoBoundary.admissible f p with
  | false => simpa [applySite,h] using (show Resources f f from ⟨le_rfl,le_rfl,fun _ h => h⟩)
  | true => simpa [applySite,h] using (FanoBoundary.admitted h).2.2

theorem sweep_resources (ps : List FanoBoundary.Packet) (f : Formula) :
    Resources f (ps.foldl applySite f) := by
  induction ps generalizing f with
  | nil => exact ⟨le_rfl,le_rfl,fun _ h => h⟩
  | cons p ps ih =>
    have first := apply_resources f p
    have rest := ih (applySite f p)
    exact ⟨rest.rows.trans first.rows,rest.literals.trans first.literals,
      fun _ used => first.names (rest.names used)⟩

private theorem sweep_sat (ps : List FanoBoundary.Packet) (f : Formula) :
    (ps.foldl applySite f).NAESatisfiable ↔ f.NAESatisfiable := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change (ps.foldl applySite (applySite f p)).NAESatisfiable ↔ _
    rw [ih]
    cases h : FanoBoundary.admissible f p with
    | false => simp [applySite,h]
    | true => simpa [applySite,h] using FanoBoundary.contract_sat (FanoBoundary.admitted h).1

private theorem sweep_fixed (ps : List FanoBoundary.Packet) (f : Formula)
    (blocked : ∀ p ∈ ps, ¬ FanoBoundary.admissible f p) : ps.foldl applySite f = f := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have head := blocked p List.mem_cons_self
    simp only [List.foldl_cons,applySite,ite_eq_right head]
    exact ih (fun q used => blocked q (List.mem_cons_of_mem _ used))

private theorem sweep_strict (ps : List FanoBoundary.Packet) (f : Formula)
    (found : ∃ p ∈ ps, FanoBoundary.admissible f p = true) : (ps.foldl applySite f).length < f.length := by
  induction ps with
  | nil => simp at found
  | cons p ps ih =>
    cases h : FanoBoundary.admissible f p with
    | false =>
      have tail : ∃ q ∈ ps, FanoBoundary.admissible f q = true := by
        obtain ⟨q,listed,yes⟩ := found
        rcases List.mem_cons.mp listed with rfl | there
        · simp [h] at yes
        · exact ⟨q,there,yes⟩
      simpa [applySite,h] using ih tail
    | true =>
      have shorter := (sweep_resources ps (FanoBoundary.contract f p)).rows.trans_lt
        (FanoBoundary.admitted h).2.1
      simpa [applySite,h] using shorter

theorem site_sweep_strict_iff (f : Formula) :
    (siteSweep f).length < f.length ↔ FanoBoundary.pick f ≠ none := by
  constructor
  · intro smaller none
    have fixed := sweep_fixed (FanoBoundary.candidates f) f (List.find?_eq_none.mp none)
    have eq : (siteSweep f).length = f.length := congrArg List.length fixed
    omega
  · intro notEmpty
    cases hit : FanoBoundary.pick f with
    | none => exact (notEmpty hit).elim
    | some p =>
      exact sweep_strict _ _ ⟨p,List.mem_of_find?_eq_some hit,List.find?_some hit⟩

def advance (f : Formula) : Option Formula :=
  let es := edges f
  if es.isEmpty then
    let g := siteSweep f
    if g.length < f.length then some g else none
  else some (prepareWith f es)

def step (f : Formula) : Formula := (advance f).getD f

def run (f : Formula) : Nat → Formula
  | 0 => f
  | k+1 => match advance f with
    | none => f
    | some g => run g k

def close (f : Formula) : Formula := run f (measure f)

theorem advance_cases {f g : Formula} (hit : advance f = some g) :
    (edges f ≠ [] ∧ g = prepare f) ∨
      (edges f = [] ∧ (siteSweep f).length < f.length ∧ g = siteSweep f) := by
  by_cases empty : edges f = []
  · refine .inr ⟨empty,?_⟩
    by_cases shorter : (siteSweep f).length < f.length
    · exact ⟨shorter,by simpa [advance,empty,shorter] using hit.symm⟩
    · simp [advance,empty,shorter] at hit
  · exact .inl ⟨empty,by simpa [advance,empty,prepare] using hit.symm⟩

theorem terminal_iff (f : Formula) :
    advance f = none ↔ edges f = [] ∧ FanoBoundary.pick f = none := by
  by_cases empty : edges f = []
  · simp [advance,empty,site_sweep_strict_iff]
  · simp [advance,empty]

theorem advance_sat {f g : Formula} (hit : advance f = some g) :
    g.NAESatisfiable ↔ f.NAESatisfiable := by
  rcases advance_cases hit with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact prepare_sat f
  · exact sweep_sat _ _

theorem advance_resources {f g : Formula} (hit : advance f = some g) : Resources f g := by
  rcases advance_cases hit with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact prepare_resources f
  · exact sweep_resources _ _

theorem advance_strict {f g : Formula} (hit : advance f = some g) : measure g < measure f := by
  rcases advance_cases hit with ⟨found,rfl⟩ | ⟨_,strict,rfl⟩
  · exact prepare_strict found
  · have names := names_not_growing (sweep_resources (FanoBoundary.candidates f) f)
    change (siteSweep f).numVars ≤ f.numVars at names
    unfold measure
    omega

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

theorem rounds_sat (k : Nat) (f : Formula) : (step^[k] f).NAESatisfiable ↔ f.NAESatisfiable := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih]
    cases hit : advance f with
    | none => simp [step,hit]
    | some g => simpa [step,hit] using advance_sat hit

theorem close_sat (f : Formula) : (close f).NAESatisfiable ↔ f.NAESatisfiable := by
  rw [close,run_agrees]
  exact rounds_sat _ _

theorem run_terminal (k : Nat) (f : Formula) (charged : measure f ≤ k) :
    advance (run f k) = none := by
  induction k generalizing f with
  | zero =>
    have size : f.length = 0 := by unfold measure at charged; omega
    obtain rfl := List.length_eq_zero_iff.mp size
    rfl
  | succ k ih =>
    cases hit : advance f with
    | none => simp [run,hit]
    | some g =>
      simpa only [run,hit] using ih g (Nat.le_of_lt_succ ((advance_strict hit).trans_le charged))

theorem close_terminal (f : Formula) :
    edges (close f) = [] ∧ FanoBoundary.pick (close f) = none :=
  (terminal_iff ..).mp (run_terminal _ _ le_rfl)

theorem close_no_binary (f : Formula) (u v : Lit) : [u,v] ∉ close f := by
  intro row
  have seen := binary_edge row
  rw [(close_terminal f).1] at seen
  exact List.not_mem_nil seen

theorem close_no_pairs (f : Formula) : Quotient.edges (close f) = [] := by
  have no := (close_terminal f).1
  exact (List.append_eq_nil_iff.mp no).2

theorem close_idempotent (f : Formula) : close (close f) = close f := by
  have fixed := (terminal_iff ..).mpr (close_terminal f)
  change run (close f) (measure (close f)) = close f
  cases measure (close f) <;> simp [run,fixed]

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
    (encCNF (step^[k] f)).length ≤ FanoBoundary.storage f :=
  resources_encoded_size (rounds_resources k f)

#print axioms advance_cases
#print axioms sweep_resources
#print axioms site_sweep_strict_iff
#print axioms terminal_iff
#print axioms advance_sat
#print axioms advance_strict
#print axioms run_agrees
#print axioms close_sat
#print axioms close_terminal
#print axioms close_no_binary
#print axioms close_no_pairs
#print axioms close_idempotent
#print axioms rounds_storage

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ParityClosure
