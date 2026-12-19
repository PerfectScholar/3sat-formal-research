
import ResidualCyclicWindowRelativeBinaryArmTwoEdgePathsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 3100000
set_option maxRecDepth 15000

def fixture (closed : Bool) : Rows :=
  [pickRow 0, pin (right 0) true, pin (right 1) true, pin (right 2) closed]

def checked (closed : Bool) (cut : List Nat) : Bool :=
  XORSAT.solve (fixture closed ++ cut.map fun i => pin (left i) false)

theorem affine_controls :
    checked true [] = true ∧ (List.range 3).all (fun i => checked true [i]) = true ∧
      checked true [0,1] = true ∧ checked true [0,2] = true ∧ checked true [1,2] = true ∧
      checked true [0,1,2] = false ∧ checked false [0,1] = true := by
  decide +kernel

private theorem fixture_exterior (closed : Bool) : Exterior 3 (fixture closed) := by
  intro e he v hv
  simp only [fixture, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · simp [pickRow] at hv
    rcases hv with rfl | rfl | rfl <;> exact off_low (by decide)
  · simp [pin] at hv
    subst v
    exact off_low (by decide)
  · simp [pin] at hv
    subst v
    exact off_low (by decide)
  · simp [pin] at hv
    subst v
    exact off_low (by decide)

theorem closed_unsatisfiable : ¬ Satisfiable (assemble 3 (fixture true)) := by
  intro h
  obtain ⟨a, ext, sep⟩ := (mixed_exact (fixture_exterior true)).mp h
  have out := ((holds_append ..).mp ext).1
  have allOff (i : Nat) (hi : i < 3) : a (left i) = false := by
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have live : pin (right i) true ∈ fixture true := by
      rcases casesI with rfl | rfl | rfl <;> simp [fixture]
    exact Bool.eq_false_iff.mpr (fun on => sep i hi ⟨on, (pin_exact ..).mp (out _ live)⟩)
  have impossible : checked true [0,1,2] = true := by
    apply (XORSAT.solve_eq_true_iff ..).mpr
    refine ⟨a, fun e he => ?_⟩
    rcases List.mem_append.mp he with h | h
    · exact out e h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have bound : i < 3 := by simp at hi; omega
      exact (pin_exact ..).mpr (allOff i bound)
  rw [show checked true [0,1,2] = false by decide +kernel] at impossible
  exact Bool.noConfusion impossible

theorem open_satisfiable : Satisfiable (assemble 3 (fixture false)) := by
  let a (v : Nat) := v == left 2 || v == right 0 || v == right 1
  apply (mixed_exact (fixture_exterior false)).mpr
  refine ⟨a, ?_, ?_⟩
  · rw [holds_append]
    refine ⟨?_, (quiet_exact 3 a).mpr ?_⟩
    · intro e he
      simp only [fixture, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide +kernel
    · refine ⟨by decide +kernel, by decide +kernel, fun i hi => ?_⟩
      have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases casesI with rfl | rfl | rfl <;> decide +kernel
  · intro i hi
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases casesI with rfl | rfl | rfl <;> decide +kernel

theorem matched_sources :
    Satisfiable (image [[(42,true)],[(42,true)]]) ∧
      ¬ Satisfiable (image [[(42,true)],[(42,false)]]) := by
  constructor
  · apply (image_exact _).mpr
    change (∀ c ∈ ([[(42,true)],[(42,true)]] : CNF Nat), c.length ≤ 3) ∧
      (∃ a, CNF.eval a ([[(42,true)],[(42,true)]] : CNF Nat) = true)
    exact ⟨by simp, fun _ => true, by decide +kernel⟩
  · intro h
    have source := (image_exact _).mp h
    obtain ⟨a, yes⟩ := source.2
    cases h : a 42 <;> simp [CNF.eval_cons, Clause.eval_cons, Literal.eval, h] at yes

#eval ((List.range 3).map (fun i => checked true [i]),
  ([[0,1],[0,2],[1,2]] : List (List Nat)).map (checked true), checked true [0,1,2],
  checked false [0,1], (assemble 3 (fixture false)).2.length)

#print axioms affine_controls
#print axioms closed_unsatisfiable
#print axioms open_satisfiable
#print axioms matched_sources

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Controls
