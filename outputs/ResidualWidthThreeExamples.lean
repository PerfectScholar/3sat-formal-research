import ResidualWidthThreeNative
import ResidualWidthThreeGrowth
import ResidualWidthFreePivot
import ResidualContextualBinaryExamples

namespace CanonicalResidual.WidthThreeProjection

open Cslib.Logic.PL

set_option maxRecDepth 32768
set_option maxHeartbeats 2600000

def sixToNine : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,true),(1,true),(4,true)],
   [(0,false),(1,true),(5,true)],[(0,false),(1,true),(6,true)],[(0,false),(1,true),(7,true)]]

theorem growth_accepted : sixToNine.length = 6 ∧ (candidate (sixToNine,0)).length = 9 ∧
    accepts (sixToNine,0) = true ∧ WidthFreePivot.eligible (sixToNine,0) = false := by decide +kernel

theorem growth_binary_rejected : ContextualBinaryPivot.summary (sixToNine,0) = none := by
  let shared (v : Nat) := v == 1
  let left (v : Nat) := decide (2 ≤ v ∧ v ≤ 4)
  let right (v : Nat) := decide (5 ≤ v ∧ v ≤ 7)
  have fails : TerminalCertificate.majorityCheck (ContextualBinaryPivot.phases (sixToNine,0)) shared left right = true :=
    by decide +kernel
  exact TerminalCertificate.checked_none fails

def subsumedWide : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],[(1,true),(2,true),(3,true)]]

theorem subsumed_width_four :
    [(1,true),(2,true),(3,true),(4,true)] ∈ raw (subsumedWide,0) ∧
    candidate (subsumedWide,0) = [[(1,true),(2,true),(3,true)]] ∧ accepts (subsumedWide,0) = true := by
  decide +kernel

def recoverable : CNF Nat :=
  [[(3,false),(5,true),(6,false)],[(0,false),(1,false),(2,true)],[(1,false),(2,false),(4,true)],
   [(2,true),(3,true),(5,true)],[(0,true),(1,false),(3,true)],[(0,false),(1,false),(6,false)],
   [(1,false),(3,true),(4,false)],[(1,true),(4,false),(6,false)],[(0,true),(4,true),(5,true)],
   [(4,false),(5,true),(6,true)],[(2,false),(4,false),(5,false)]]

private def masks (v : Nat) : Nat × Nat × Nat :=
  ([(0,6,26),(16,64,88),(0,10,18),(0,68,96),(1,32,74),(4,16,84),(0,18,48)] : List (Nat × Nat × Nat)).getD v (0,0,0)

private theorem recoverable_no_binary (v : Nat) (small : v < 7) :
    ContextualBinaryPivot.summary (recoverable,v) = none := by
  apply TerminalCertificate.checked_none (a := (masks v).1.testBit)
    (b := (masks v).2.1.testBit) (c := (masks v).2.2.testBit)
  interval_cases v <;> decide +kernel

private theorem prior_stops {f : CNF Nat} (earlier : GuardSupport.SourceProjection.probeThree f = none)
    (within : (f.all fun r => decide (r.length ≤ 3)) = true) (terminal : TwoTerminal.finishBinary f = none)
    (rejects : ∀ v ∈ f.distinctVars, ContextualBinaryPivot.summary (f,v) = none) :
    ContextualBinaryPivot.probeThree f = none := by
  have no : ContextualBinaryPivot.pick f = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    simp [rejects v hv]
  have one : ContextualBinaryPivot.step f = f := by simp [ContextualBinaryPivot.step,no]
  have closure : ContextualBinaryPivot.close f = f := by
    rw [ContextualBinaryPivot.close,Function.iterate_fixed one]
  simp [ContextualBinaryPivot.probeThree,earlier,ContextualBinaryPivot.attempt,closure,within,terminal]

theorem recoverable_previous : ContextualBinaryPivot.probeThree recoverable = none := by
  apply prior_stops (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro v hv
  have names : recoverable.distinctVars.all (fun v => decide (v < 7)) = true := by decide +kernel
  exact recoverable_no_binary v (of_decide_eq_true (List.all_eq_true.mp names v hv))

theorem recoverable_new : UniformAutarky.step recoverable false = recoverable ∧
    close recoverable = [] ∧ probeThree recoverable = some true := by
  have uniform : UniformAutarky.step recoverable false = recoverable := by decide +kernel
  have closed : close recoverable = [] := by decide +kernel
  refine ⟨uniform,closed,?_⟩
  rw [probeThree,recoverable_previous]
  simp only [Option.elim_none,attempt,uniform,closed]
  decide +kernel

def signedCycle : CNF Nat := ContextualBinaryPivot.signCycle.map fun r => r.map fun l => (l.1,l.2 != decide (l.1 < 3))

private def signedMasks (v : Nat) : Nat × Nat × Nat :=
  ([(0,10,12),(0,84,112),(0,41,104),(1,80,83),(0,35,38),(0,65,66),(1,2,4)] :
    List (Nat × Nat × Nat)).getD v (0,0,0)

theorem signedCycle_previous : ContextualBinaryPivot.probeThree signedCycle = none := by
  apply prior_stops (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro v hv
  have names : signedCycle.distinctVars.all (fun v => decide (v < 7)) = true := by decide +kernel
  have small := of_decide_eq_true (List.all_eq_true.mp names v hv)
  apply TerminalCertificate.checked_none (a := (signedMasks v).1.testBit)
    (b := (signedMasks v).2.1.testBit) (c := (signedMasks v).2.2.testBit)
  interval_cases v <;> decide +kernel

theorem signedCycle_stops :
    UniformAutarky.step signedCycle false = signedCycle ∧ UniformAutarky.step signedCycle true = signedCycle ∧
    pick signedCycle = none ∧ probeThree signedCycle = none := by
  have no : pick signedCycle = none := by decide +kernel
  have uniform : UniformAutarky.step signedCycle false = signedCycle := by decide +kernel
  have one : step signedCycle = signedCycle := by simp [step,no]
  have closure : close signedCycle = signedCycle := by rw [close,Function.iterate_fixed one]
  refine ⟨uniform,by decide +kernel,no,?_⟩
  rw [probeThree,signedCycle_previous]
  simp only [Option.elim_none,attempt,uniform,closure]
  decide +kernel

theorem signedCycle_has_model : signedCycle.Satisfiable :=
  ⟨fun v => decide (v < 3),by decide +kernel⟩

end CanonicalResidual.WidthThreeProjection

#print axioms CanonicalResidual.WidthThreeProjection.growth_accepted
#print axioms CanonicalResidual.WidthThreeProjection.recoverable_new
#print axioms CanonicalResidual.WidthThreeProjection.signedCycle_stops
