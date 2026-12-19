import ResidualAffineSignalExteriorSupportDimensionApex

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension.Run

open Cslib Cslib.Logic.PL PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (Names)
open Triangle (NearBipartite Palette)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 8200
set_option maxHeartbeats 4500000

abbrev Plan := Wires.Source × Palette

def packedQuery (qi : Plan × Nat) : State :=
  query (qi.1.1.1,Wires.boundary qi.1.1) qi.1.2 qi.2

def probe (qi : Plan × Nat) : Bool := (AffineRelativeBasis.solveRank 1 (packedQuery qi)).getD false

theorem probe_exact {p : Plan} (thin : ProjectedPins.Binary p.1.1) (i : Nat) :
    probe (p,i) = true ↔ Satisfiable (packedQuery (p,i)) := by
  let s := packedQuery (p,i)
  have count : (AffineRelativeBasis.project s).1.length ≤ 1 := (AffineRows.project_length _ _).trans (by rfl)
  have available := (AffineRelativeBasis.solveRank_domain 1 s).mpr
    ⟨thin,.inr ⟨(AffineRelativeBasis.project s).1,count,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp available
  exact (show probe (p,i) = b by simp only [probe,show packedQuery (p,i) = s from rfl,answer,Option.getD_some]).symm ▸
    AffineRelativeBasis.solveRank_exact answer

def decidePlan (p : Plan) : Bool := (List.range 3).any fun i => probe (p,i)

theorem decidePlan_exact {q : Wires.Source} {p : Palette} (good : Wires.Ready q)
    (selected : layout (Triangle.Wired.graph q) = some p) :
    decidePlan (q,p) = true ↔ Satisfiable (Wires.input q) := by
  have probes : decidePlan (q,p) = true ↔ ∃ i : Fin 3,Satisfiable (packedQuery ((q,p),i.val)) := by
    rw [decidePlan,List.any_eq_true]
    constructor
    · rintro ⟨i,inside,yes⟩
      exact ⟨⟨i,List.mem_range.mp inside⟩,(probe_exact good.1 i).mp yes⟩
    · rintro ⟨i,sat⟩
      exact ⟨i.val,List.mem_range.mpr i.isLt,(probe_exact good.1 i.val).mpr sat⟩
  have trade : (∃ a : Nat → Bool,q.1.eval a = true ∧ support (Wires.boundary q) a ≠ []) ↔ Satisfiable (Wires.input q) := by
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨w,_,valid⟩ := (Wires.input_projection good a).mpr h
      exact ⟨w,valid⟩
    · rintro ⟨a,valid⟩
      exact ⟨a,(Wires.input_projection good a).mp ⟨a,fun _ _ => rfl,valid⟩⟩
  exact probes.trans ((colour_queries_exact (List.nodup_dedup _) (layout_detects good.1 selected)).trans trade)

def solve (q : Wires.Source) : Option Bool :=
  if Wires.ready q then (layout (Triangle.Wired.graph q)).map (fun p => decidePlan (q,p)) else none

theorem solve_iff (q : Wires.Source) : (solve q).isSome = true ↔ Wires.Ready q ∧ NearBipartite (Triangle.Wired.graph q) := by
  by_cases good : Wires.Ready q
  · simp [solve,(Wires.ready_exact q).mpr good,good,layout_iff]
  · have no : Wires.ready q ≠ true := fun yes => good ((Wires.ready_exact q).mp yes)
    simp [solve,no,good]

theorem solve_exact {q : Wires.Source} {b : Bool} (found : solve q = some b) : b = true ↔ Satisfiable (Wires.input q) := by
  unfold solve at found
  split at found
  · rename_i yes
    obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp found
    exact decidePlan_exact ((Wires.ready_exact q).mp yes) selected
  · contradiction

theorem solve_retains {q : Wires.Source} {b : Bool} (old : Triangle.Wired.solve q = some b) : solve q = some b := by
  obtain ⟨good,_,near⟩ := (Triangle.Wired.solve_iff q).mp (by simp [old])
  obtain ⟨c,answer⟩ := Option.isSome_iff_exists.mp ((solve_iff q).mpr ⟨good,near⟩)
  have same : c = b := Bool.eq_iff_iff.mpr ((solve_exact answer).trans (Triangle.Wired.solve_exact old).symm)
  exact same ▸ answer

def run (s : State) : Option Bool := (WireEntry.recognize s).bind solve

theorem run_input {q : Wires.Source} (good : Wires.Ready q) : run (Wires.input q) = solve q := by
  simp only [run,WireEntry.recognize_input good,Option.bind_some]

theorem run_exact {s : State} {b : Bool} (found : run s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨q,selected,answer⟩ := Option.bind_eq_some_iff.mp found
  have good := ((solve_iff q).mp (by simp [answer])).1
  exact (solve_exact answer).trans (exists_congr (WireEntry.recognize_exact selected good))

theorem run_retains {s : State} {b : Bool} (old : Triangle.Wired.run s = some b) : run s = some b := by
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

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension.Run
