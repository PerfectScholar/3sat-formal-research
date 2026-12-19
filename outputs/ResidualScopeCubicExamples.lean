import ResidualScopeCubicEquations

/-! The variable multiples can refute a signed instance left open by the row corners. -/
namespace CanonicalResidual.NAE.CubicMoments.Examples

open Cslib.Logic.PL Cslib.Complexity

def rows : CNF Nat :=
  [[(0,true),(1,false),(3,true)],
   [(0,true),(2,true),(4,true)],
   [(1,true),(2,false),(4,true)],
   [(0,false),(3,true),(4,true)],
   [(1,true),(3,true),(4,false)]]

def encodeRows (rs : CNF Nat) : CNF Nat := rs.flatMap fun r => [r,GlobalCut.opposite r]

def fixture : CNF Nat := encodeRows rows

def cornersBoard (f : CNF Nat) : XORSAT.System :=
  (QuadraticMoments.equations f).map liftEquation ++ f.map (fun r => corner (args r))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem fixture_quadratic_open :
    QuadraticMoments.refutes (SharedSelectors.compile fixture) = false := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem fixture_corners_open :
    XORSAT.solve (cornersBoard (SharedSelectors.compile fixture)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem fixture_rejected : refutes (SharedSelectors.compile fixture) = true := by
  decide +kernel

theorem fixture_unsatisfiable : ¬ fixture.Satisfiable := by
  intro model
  have width : ∀ r ∈ fixture, r.length ≤ 3 := by decide +kernel
  exact refutes_sound (SharedSelectors.compile_width fixture) fixture_rejected
    ((SharedSelectors.compile_exact fixture).mpr ⟨width,model⟩)

theorem fixture_deleted_satisfiable : (encodeRows rows.tail).Satisfiable := by
  refine ⟨fun v => v == 1 || v == 2,?_⟩
  decide +kernel

end CanonicalResidual.NAE.CubicMoments.Examples
