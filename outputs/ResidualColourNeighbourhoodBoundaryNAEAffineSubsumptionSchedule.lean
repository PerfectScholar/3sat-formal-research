import ResidualColourNeighbourhoodBoundaryNAEAffineSubsumptionBatch

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open FourBoundary.Affine (Board BoardSat)
open FourBoundary.Affine.Joint.Mixed (StepBudget)

set_option maxRecDepth 21500
set_option maxHeartbeats 4600000

def pruneNormalized (s : Board) : Board := trim (FourBoundary.Affine.Joint.normalize s)

theorem pruneNormalized_sat (s : Board) : BoardSat (pruneNormalized s) ↔ BoardSat s :=
  (trim_sat _).trans (FourBoundary.Affine.Joint.normalize_sat s)

def step (s : Board) : Option Board :=
  let pruned := pruneNormalized s
  if pruned.2.length < s.2.length then some pruned else FiveBoundary.step s

theorem step_sat {s t : Board} (found : step s = some t) : BoardSat t ↔ BoardSat s := by
  by_cases smaller : (pruneNormalized s).2.length < s.2.length
  · have eq : pruneNormalized s = t := by simpa [step,smaller] using found
    exact eq ▸ pruneNormalized_sat s
  · exact FiveBoundary.step_sat (by simpa [step,smaller] using found)

theorem step_bounds {s t : Board} (found : step s = some t) : StepBudget s t := by
  by_cases smaller : (pruneNormalized s).2.length < s.2.length
  · have eq : pruneNormalized s = t := by simpa [step,smaller] using found
    subst t
    have capacity : (pruneNormalized s).1.length ≤ s.1.length := AffineRows.project_length ..
    refine ⟨smaller,by omega,fun e used => ?_,fun r used => ?_⟩
    · have form := AffineRows.project_board s.1 (FourBoundary.Affine.Joint.affineOnly s) e used
      exact ⟨form.length_le.trans (Nat.le_max_right _ _),fun _ hx =>
        FourBoundary.Affine.Joint.carrier_vars.mpr (.inr (form.subset hx))⟩
    · have raw : (pruneNormalized s).2.Sublist s.2 := trim_raw_sublist _
      have listed := raw.subset used
      refine ⟨.inl listed,fun x inRow => ?_⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inRow
      exact CNF.mem_vars.mpr ⟨r,listed,l.2,hl⟩
  · exact FiveBoundary.step_bounds (by simpa [step,smaller] using found)

def tick (s : Board) : Board := (step s).getD s

def run (s : Board) : Nat → Board
  | 0 => s
  | k+1 => match step s with
    | none => s
    | some t => run t k

def close (s : Board) : Board := run s s.2.length

theorem run_agrees (k : Nat) (s : Board) : run s k = tick^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | none =>
      have fixed : tick s = s := by simp [tick,h]
      simp [run,h,Function.iterate_fixed fixed]
    | some t =>
      rw [Function.iterate_succ_apply]
      simpa only [run,tick,h,Option.getD_some] using ih t

theorem run_sat (k : Nat) (s : Board) : BoardSat (run s k) ↔ BoardSat s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | none => simp [run,h]
    | some t => simpa [run,h,ih] using step_sat h

theorem close_sat (s : Board) : BoardSat (close s) ↔ BoardSat s := run_sat s.2.length s

theorem run_terminal (k : Nat) (s : Board) (enough : s.2.length ≤ k) : step (run s k) = none := by
  induction k generalizing s with
  | zero =>
    cases h : step s with
    | none => exact h
    | some t => exact (by have less := (step_bounds h).1; omega : False).elim
  | succ k ih =>
    cases h : step s with
    | none => simp [run,h]
    | some t => simpa only [run,h] using ih t (by have less := (step_bounds h).1; omega)

theorem close_terminal (s : Board) : step (close s) = none := run_terminal _ _ le_rfl

def solveBoard (s : Board) : Option Bool :=
  (FiveBoundary.finish (close (seed s))).orElse (fun _ => FiveBoundary.solveBoard s)

theorem solveBoard_exact {s : Board} {b : Bool} (found : solveBoard s = some b) :
    b = true ↔ BoardSat s := by
  cases h : FiveBoundary.finish (close (seed s)) with
  | none => exact FiveBoundary.solveBoard_exact (by simpa [solveBoard,h] using found)
  | some a =>
    exact (FiveBoundary.finish_exact (h.trans (by simpa [solveBoard,h] using found))).trans
      ((close_sat _).trans (seed_sat _))

theorem solves_prior {s : Board} {b : Bool} (old : FiveBoundary.solveBoard s = some b) :
    solveBoard s = some b := by
  cases h : FiveBoundary.finish (close (seed s)) with
  | none => simp [solveBoard,h,old]
  | some a =>
    have same : (a = true) ↔ b = true :=
      (((FiveBoundary.finish_exact h).trans (close_sat _)).trans (seed_sat _)).trans
        (FiveBoundary.solveBoard_exact old).symm
    cases a <;> cases b <;> simp_all [solveBoard]

def solve (f : Formula) : Option Bool :=
  (solveBoard ([],f)).orElse (fun _ => FiveBoundary.solve f)

theorem solve_exact {f : Formula} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases h : solveBoard ([],f) with
  | none => exact FiveBoundary.solve_exact (by simpa [solve,h] using found)
  | some a =>
    have board := solveBoard_exact (h.trans (by simpa [solve,h] using found))
    simpa [BoardSat,AffineSystem.Holds,CNF.NAESatisfiable] using board

#print axioms step_sat
#print axioms step_bounds
#print axioms close_sat
#print axioms close_terminal
#print axioms solveBoard_exact
#print axioms solves_prior
#print axioms solve_exact

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption
