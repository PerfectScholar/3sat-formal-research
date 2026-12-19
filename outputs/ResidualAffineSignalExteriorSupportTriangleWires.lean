import ResidualAffineSignalExteriorSupportTriangle
import ResidualAffineSignalExteriorSupportWireEntry

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Triangle.Wired

open Cslib Cslib.Logic.PL PhaseJoin
open FreeProjection (Formula)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (scaffold)
open Wires (Source Ready ready input boundary locals contractFor)

set_option maxRecDepth 7400
set_option maxHeartbeats 3600000

def graph (q : Source) : Edges := edges (q.1,boundary q)
def build (q : Source × Palette) : State := contractFor q.1 (code q.2)

def compile (q : Source) : Option State :=
  if ready q then (paint (graph q)).map (fun colour => build (q,colour)) else none

private theorem compile_data {q : Source} {t : State} (found : compile q = some t) :
    Ready q ∧ ∃ p,paint (graph q) = some p ∧ t = build (q,p) := by
  unfold compile at found
  split at found
  · rename_i pass
    obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨(Wires.ready_exact q).mp pass,p,selected,rfl⟩
  · contradiction

theorem compile_iff (q : Source) : (compile q).isSome = true ↔ Ready q ∧ ¬ ContainsTriangle (graph q) ∧ NearBipartite (graph q) := by
  by_cases good : ready q = true
  · simp only [compile,good,ite_true,Option.isSome_map,paint_iff,(Wires.ready_exact q).mp good,true_and]
  · have no : ¬ Ready q := fun yes => good ((Wires.ready_exact q).mpr yes)
    simp [compile,good,no]

theorem compile_exact {q : Source} {t : State} (found : compile q = some t) :
    Satisfiable t ↔ Satisfiable (input q) := by
  obtain ⟨good,p,chosen,rfl⟩ := compile_data found
  exact Wires.contractFor_exact good (paint_detects good.1 (List.nodup_dedup _) chosen)

theorem compile_live_count {q : Source} {t : State} (found : compile q = some t) :
    (scaffold t).distinctVars.length + (locals q).length = (scaffold (input q)).distinctVars.length + 2 := by
  obtain ⟨good,p,_,rfl⟩ := compile_data found
  exact Wires.contractFor_live_count good (fun v _ => code_nonzero p v)

def solve (q : Source) : Option Bool := (compile q).bind (AffineRelativeBasis.solveRank 2)

theorem solve_exact {q : Source} {b : Bool} (found : solve q = some b) : b = true ↔ Satisfiable (input q) := by
  obtain ⟨t,built,done⟩ := Option.bind_eq_some_iff.mp found
  exact (AffineRelativeBasis.solveRank_exact done).trans (compile_exact built)

theorem solve_iff (q : Source) : (solve q).isSome = true ↔ Ready q ∧ ¬ ContainsTriangle (graph q) ∧ NearBipartite (graph q) := by
  rw [← compile_iff]
  cases built : compile q with
  | none => simp [solve,built]
  | some t =>
    obtain ⟨good,p,_,rfl⟩ := compile_data built
    have shape := Wires.contractFor_shape good.1 (code p)
    have count : (AffineRelativeBasis.project (build (q,p))).1.length ≤ 2 :=
      (AffineRows.project_length _ _).trans shape.1.le
    have answer := (AffineRelativeBasis.solveRank_domain 2 (build (q,p))).mpr
      ⟨shape.2,.inr ⟨(AffineRelativeBasis.project (build (q,p))).1,count,fun _ _ => Iff.rfl⟩⟩
    simpa only [solve,built,Option.bind_some,Option.isSome_some,iff_true] using answer

theorem solve_retains {q : Source} {b : Bool} (old : Wires.solve q = some b) : solve q = some b := by
  obtain ⟨good,bi⟩ := (Wires.solve_iff q).mp (by simp [old])
  have existsAnswer := (solve_iff q).mpr ⟨good,bipartite_triangle_free bi,.inl bi⟩
  obtain ⟨new,answer⟩ := Option.isSome_iff_exists.mp existsAnswer
  have same : new = b := Bool.eq_iff_iff.mpr ((solve_exact answer).trans (Wires.solve_exact old).symm)
  exact same ▸ answer

def run (s : State) : Option Bool := (WireEntry.recognize s).bind solve

theorem run_exact {s : State} {b : Bool} (found : run s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨q,selected,answer⟩ := Option.bind_eq_some_iff.mp found
  have good := ((solve_iff q).mp (by simp [answer])).1
  exact (solve_exact answer).trans (exists_congr (WireEntry.recognize_exact selected good))

theorem run_input {q : Source} (good : Ready q) : run (input q) = solve q := by
  simp only [run,WireEntry.recognize_input good,Option.bind_some]

theorem run_retains {s : State} {b : Bool} (old : WireEntry.run s = some b) : run s = some b := by
  obtain ⟨q,selected,answer⟩ := Option.bind_eq_some_iff.mp old
  simp only [run,selected,Option.bind_some,solve_retains answer]

def solveState (k rank : Nat) (s : State) : Option Bool := (run s).orElse fun _ => OneSignal.solve k rank s

def solveSignals (k rank : Nat) (f : Formula) : Option Bool :=
  solveState k rank (CanonicalResidual.AffineSignalProjection.Dependence.compile f)

theorem solveState_exact {k rank : Nat} {s : State} {b : Bool} (found : solveState k rank s = some b) :
    b = true ↔ Satisfiable s := by
  cases known : run s with
  | none => exact OneSignal.solve_exact (by simpa only [solveState,known,Option.orElse_none] using found)
  | some prior =>
    have eq : prior = b := Option.some.inj (by simpa only [solveState,known,Option.orElse_some] using found)
    subst b
    exact run_exact known

theorem solveSignals_exact {k rank : Nat} {f : Formula} {b : Bool} (found : solveSignals k rank f = some b) :
    b = true ↔ ∃ a,f.eval (value a) = true :=
  (solveState_exact found).trans (CanonicalResidual.AffineSignalProjection.Dependence.compile_exact f)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Triangle.Wired
