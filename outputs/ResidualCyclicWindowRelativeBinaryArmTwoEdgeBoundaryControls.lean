
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeBoundaryNative
import ResidualCyclicWindowRelativeBinaryArmTwoEdgePathsControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Boundary.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 3400000
set_option maxRecDepth 16000

private def mix (e f : AffineEquation Nat) : AffineEquation Nat :=
  ⟨e.vars ++ f.vars, e.rhs ^^ f.rhs⟩

def scrambled (closed : Bool) : State :=
  let ends := UniformPath.differ (size 3) 0
  (TwoEdgePaths.Controls.fixture closed ++ (quiet 3 ++ (mix ends (pickRow 0) :: (topology 3).tail)),
    board (size 3))

def additionalTargetPin : State :=
  (pin (size 3+middle 0) false :: (scrambled false).1, (scrambled false).2)

def latent (closed : Bool) : State :=
  let ext := [⟨[left 0,right 0,1000000007],true⟩, pin (left 0) true]
  assemble 1 (if closed then pin (right 0) true :: ext else ext)

def rankOne : State := assemble 3 [pickRow 0]

def naive (cap : Nat) (s : State) : Option Bool :=
  (recover s).bind (AffineRelativeBasis.solveRank cap)


private theorem mixed_exact (e f : AffineEquation Nat) (a : Nat → Bool) (hf : f.Holds a) :
    (mix e f).Holds a ↔ e.Holds a := by
  change (f.vars.map a).sum = f.rhs at hf
  change ((e.vars ++ f.vars).map a).sum = (e.rhs ^^ f.rhs) ↔ (e.vars.map a).sum = e.rhs
  rw [List.map_append,List.sum_append,hf,Bool.add_eq_xor]
  generalize (e.vars.map a).sum = x
  cases x <;> cases e.rhs <;> cases f.rhs <;> decide

theorem scrambled_affine (closed : Bool) (a : Nat → Bool) :
    (scrambled closed).1.Holds a ↔ (assemble 3 (TwoEdgePaths.Controls.fixture closed)).1.Holds a := by
  let outer := TwoEdgePaths.Controls.fixture closed
  let ends := UniformPath.differ (size 3) 0
  let tail := (topology 3).tail
  have suffix : topology 3 = ends :: tail := rfl
  change (outer ++ (quiet 3 ++ mix ends (pickRow 0) :: tail) : Rows).Holds a ↔
    (outer ++ (quiet 3 ++ topology 3) : Rows).Holds a
  rw [holds_append outer (quiet 3 ++ mix ends (pickRow 0) :: tail) a,
    holds_append outer (quiet 3 ++ topology 3) a]
  apply and_congr_right
  intro ext
  have selected : (pickRow 0).Holds a := ext _ List.mem_cons_self
  rw [holds_append (quiet 3) (mix ends (pickRow 0) :: tail) a,
    holds_append (quiet 3) (topology 3) a]
  apply and_congr_right
  intro _
  rw [suffix]
  simp only [AffineSystem.Holds,List.forall_mem_cons,mixed_exact _ _ _ selected]

private theorem fixture_exterior (closed : Bool) : Exterior 3 (TwoEdgePaths.Controls.fixture closed) := by
  intro e he v hv
  simp only [TwoEdgePaths.Controls.fixture, List.mem_cons, List.not_mem_nil, or_false] at he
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

theorem hidden_terminal_recovered (closed : Bool) :
    UniformPath.differ (size 3) 0 ∉ (scrambled closed).1 ∧
    recover (scrambled closed) = some (ports 3 (readOutside 3 (scrambled closed).1)) := by
  refine ⟨?_,recover_complete (fixture_exterior closed) rfl (scrambled_affine closed)⟩
  cases closed <;> decide

private theorem same_result (closed : Bool) :
    Satisfiable (scrambled closed) ↔ Satisfiable (assemble 3 (TwoEdgePaths.Controls.fixture closed)) :=
  exists_congr fun a => (scrambled_affine closed a).and Iff.rfl

theorem framed_models : ¬ Satisfiable (scrambled true) ∧ Satisfiable (scrambled false) :=
  ⟨fun h => TwoEdgePaths.Controls.closed_unsatisfiable ((same_result true).mp h),
    (same_result false).mpr TwoEdgePaths.Controls.open_satisfiable⟩

#eval (attempt 0 (scrambled true), attempt 1 (scrambled false),
  naive 1 (scrambled true), naive 1 (scrambled false), (recover additionalTargetPin).isSome)

#eval (attempt 0 (latent false), attempt 0 (latent true), attempt 0 rankOne, attempt 1 rankOne)

#print axioms scrambled_affine
#print axioms hidden_terminal_recovered
#print axioms framed_models

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Boundary.Controls
