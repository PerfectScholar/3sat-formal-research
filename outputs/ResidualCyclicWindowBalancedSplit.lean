import ResidualCyclicWindowWireHub

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open BinaryTorsoPath.Mixed (meet_exact_for)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components
  (pieces)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier
  (decideWithPolyBudget decideWithPolyBudget_exact)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts
  (cut cut_exact branchAnswer)

abbrev Formula := CNF Nat
abbrev Phase := Option (List Formula)
abbrev Plan := Phase × Phase

/-- An absent list is an immediate refutation by an empty clause. -/
def phase (f : Formula) : Phase :=
  if Probe.emptyRow f then none else some ((pieces f).map Prod.snd)

def phaseAnswer (test : Formula → Option Bool) (part : Phase) : Option Bool :=
  part.elim (some false) (fun fs => meet (fs.map test))

theorem phaseAnswer_exact {test : Formula → Option Bool}
    (exactness : ∀ {g b}, test g = some b → (b = true ↔ g.Satisfiable))
    {f : Formula} {b : Bool} (got : phaseAnswer test (phase f) = some b) : b = true ↔ f.Satisfiable := by
  by_cases empty : Probe.emptyRow f = true
  · have eq : false = b := by simpa [phaseAnswer,phase,empty] using got
    subst b
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,ha⟩
      have bad := (CNF.eval_eq_true_iff a f).mp ha [] ((Probe.emptyRow_iff f).mp empty)
      cases bad
    simp [no]
  · apply meet_exact_for test exactness (fun hit => empty ((Probe.emptyRow_iff f).mpr hit))
    simpa [phaseAnswer,phase,empty,List.map_map,Function.comp_def] using got

def atPivot (f : Formula) (v : Nat) : Plan := (phase (f.restrict v false),phase (f.restrict v true))

def children (p : Plan) : List Formula := p.1.getD [] ++ p.2.getD []

def candidate (f : Formula) (v : Nat) : Option Plan :=
  let p := atPivot f v
  if (children p).all (fun g => decide (g.numVars ≤ f.numVars / 2)) then some p else none

def locate (f : Formula) : Option Plan := f.distinctVars.findSome? (candidate f)

theorem locate_spec {f : Formula} {p : Plan} (found : locate f = some p) :
    (∃ v ∈ f.distinctVars, p = atPivot f v) ∧
      ∀ g ∈ children p, g.numVars ≤ f.numVars / 2 := by
  obtain ⟨v,used,reply⟩ := List.exists_of_findSome?_eq_some found
  simp only [candidate] at reply
  split at reply
  · rename_i pass
    obtain rfl := (Option.some.inj reply).symm
    exact ⟨⟨v,used,rfl⟩,fun g hg => of_decide_eq_true (List.all_eq_true.mp pass g hg)⟩
  · contradiction

/-- A frontier verdict ends the current call. Only the first size-certified pivot can spawn tasks. -/
def step (d : Nat) (f : Formula) : Option Bool ⊕ Plan :=
  match decideWithPolyBudget d f with
  | some b => .inl (some b)
  | none => (locate f).elim (.inl none) Sum.inr

theorem step_children {d : Nat} {f : Formula} {p : Plan} (ready : step d f = .inr p) :
    locate f = some p := by
  cases reviewed : decideWithPolyBudget d f with
  | some b => simp [step,reviewed] at ready
  | none =>
    cases found : locate f with
    | none => simp [step,reviewed,found] at ready
    | some plan => simpa [step,reviewed,found] using ready

def run (d : Nat) : Nat → Formula → Option Bool
  | 0, _ => none
  | k+1, f =>
    match step d f with
    | .inl b => b
    | .inr p =>
      branchAnswer (phaseAnswer (run d k) p.1,phaseAnswer (run d k) p.2)

theorem run_exact (d k : Nat) {f : Formula} {b : Bool} (got : run d k f = some b) :
    b = true ↔ f.Satisfiable := by
  induction k generalizing f b with
  | zero => simp [run] at got
  | succ k ih =>
    cases task : step d f with
    | inl reply =>
      have same : reply = some b := by simpa only [run,task] using got
      cases seen : decideWithPolyBudget d f with
      | some c =>
        have eq : c = b := by simpa [step,seen,same] using task
        exact decideWithPolyBudget_exact (eq ▸ seen)
      | none =>
        cases found : locate f <;> simp [step,seen,found,same] at task
    | inr p =>
      obtain ⟨⟨v,_,rfl⟩,_⟩ := locate_spec (step_children task)
      exact cut_exact (phaseAnswer_exact ih) (f := f) (v := v)
        (by simpa only [run,task,atPivot,cut] using got)

def solve (d : Nat) (f : Formula) : Option Bool :=
  phaseAnswer (run d (f.numVars + 1)) (phase f)

theorem solve_exact {d : Nat} {f : Formula} {b : Bool} (got : solve d f = some b) :
    b = true ↔ f.Satisfiable :=
  phaseAnswer_exact (run_exact d (f.numVars + 1)) got

def wireSolve (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then solve d (wireQuotient q) else none

theorem wireSolve_exact {d : Nat} {q : CopyQuery} {b : Bool} (got : wireSolve d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold wireSolve at got
  split at got
  · rename_i distinct
    exact (solve_exact got).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct))
  · contradiction

#print axioms locate_spec
#print axioms run_exact
#print axioms wireSolve_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit
