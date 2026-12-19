import ResidualRetainedPolarityHornNative
import ReplayImplicationPairRepair1595

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn.Tests

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.BatchRepair.Controls
  (needsThird two_pin_check_declines three_pins_restore)

set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

def staircase : CNF Nat :=
  [[(0,false)],[(0,true),(1,true)],[(1,false),(2,false)],[(2,true),(3,true)]]

theorem two_rounds_reveal_horn :
    (!(deniedAfter staircase 1).contains 2 && (deniedAfter staircase 2).contains 2) = true := by
  decide +kernel

theorem staircase_solved :
    run staircase = some true ∧ run ([(3,false)] :: staircase) = some false := by
  exact ⟨by decide +kernel,by decide +kernel⟩

attribute [local irreducible] run oriented solve in
theorem source_entry_staircase : runOrPair staircase = some true := by
  have same : oriented (initial staircase [],staircase) = staircase := by
    unfold oriented
    decide +kernel
  have yes : solve (initial staircase [],staircase) = some true := by
    rw [solve,same]
    exact staircase_solved.1
  simp [runOrPair,yes]

private def choices : CNF Nat :=
  [[(0,true),(1,true)],[(2,true),(3,true)],[(4,true),(5,true)]]

private def edge (u v : Nat) : CNF Nat :=
  [[(u,false),(v,false)],[(u+1,false),(v+1,false)]]

def path : CNF Nat := choices ++ edge 0 2 ++ edge 2 4

def triangle : CNF Nat := path ++ edge 0 4

private theorem stalled_without_denials {f : CNF Nat} (fixed : step f [] = [])
    (live : HornSAT.solve (core f []) = true) (off : f.eval (HornSAT.assignment (core f [])) = false) :
    run f = none := by
  have exactFrame : frame f = core f [] := by
    unfold frame deniedFix deniedAfter
    rw [Function.iterate_fixed fixed]
  simp [run,exactFrame,live,off]

theorem stalls_on_opposite_answers :
    run path = none ∧ run triangle = none ∧ path.Satisfiable ∧ ¬ triangle.Satisfiable := by
  refine ⟨stalled_without_denials (by decide +kernel) (by decide +kernel) (by decide +kernel),
    stalled_without_denials (by decide +kernel) (by decide +kernel) (by decide +kernel),
    ⟨fun v => [0,3,4].contains v,by decide +kernel⟩,?_⟩
  intro sat
  have thin : ∀ r ∈ triangle, r.length ≤ 2 := by decide +kernel
  have hit := (TwoSAT.solve_eq_true_iff triangle).mpr ⟨thin,sat⟩
  exact Bool.false_ne_true ((show TwoSAT.solve triangle = false from by decide +kernel).symm.trans hit)

private theorem strip_horn {r : Clause Nat} (horn : r.IsHorn) (d : Word) :
    (strip d r).IsHorn := by
  have sub : (strip d r).Sublist r :=
    (List.dedup_sublist (r.filter (keepLit d))).trans List.filter_sublist
  exact (sub.filter Prod.snd).length_le.trans horn

private theorem yes_of_horn {f : CNF Nat} (hf : f.IsHorn) (sat : f.Satisfiable) : run f = some true := by
  cases answer : run f with
  | none =>
    have decided := run_defined_of_restHorn (f := f) (fun r hr => strip_horn (hf r hr) _)
    rw [answer] at decided
    contradiction
  | some b =>
    have val := (run_exact answer).mpr sat
    simp [val]

private def controlPhase : Word := List.range 27

attribute [local irreducible] run oriented solve in
theorem repairs_third_control :
    checkPair needsThird [] = false ∧ solve (controlPhase,needsThird) = some true := by
  have recognized : (oriented (controlPhase,needsThird)).all isHornRow = true := by
    unfold oriented
    decide +kernel
  have horn : (oriented (controlPhase,needsThird)).IsHorn :=
    fun r used => (isHornRow_exact r).mp (List.all_eq_true.mp recognized r used)
  have sat : needsThird.Satisfiable := ⟨_,three_pins_restore⟩
  have valid : (oriented (controlPhase,needsThird)).Satisfiable := by
    rw [oriented,PolarityChange.formula_sat]
    exact sat
  exact ⟨two_pin_check_declines,by rw [solve]; exact yes_of_horn horn valid⟩

#eval
  ((deniedAfter staircase 0).dedup, (deniedAfter staircase 1).dedup, (deniedAfter staircase 2).dedup,
   run staircase, run ([(3,false)] :: staircase), run path, run triangle)

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn.Tests
