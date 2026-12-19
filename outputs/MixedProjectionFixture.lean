import MixedAffineProjection

/-! Exhaustive kernel checks of a small mixed input and its elimination trail. -/
namespace MixedProjectionFixture

open Cslib.Logic.PL AffineGateRows MixedAffineProjection AffineAuxiliaryProjection

def leftGate : Gate 5 := ⟨0, 1, 4, false⟩
def rightGate : Gate 5 := ⟨4, 2, 3, false⟩

def remainderCNF : CNF (Fin 5) :=
  [[(0, true), (1, true), (2, false)], [(0, false), (2, true), (3, true)]]

def fixture : CNF (Fin 5) := clauses leftGate ++ clauses rightGate ++ remainderCNF

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem hidden_coordinate : auxiliary (detach fixture) = [4] := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem retained_clauses : (transform fixture).constraints.rest = remainderCNF := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem one_row : (transform fixture).constraints.rows.length = 1 := by decide

def initial (x : Fin 5) : Bool := x == 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem initial_passes : Valid (transform fixture).constraints initial := by
  have checks : ((transform fixture).constraints.rows.all
        (fun r => decide (evaluate initial r = 0))) = true ∧
      (transform fixture).constraints.rest.eval initial = true := by decide
  exact ⟨fun r member => of_decide_eq_true (List.all_eq_true.mp checks.1 r member), checks.2⟩

theorem initial_lifts : fixture.eval (lift (transform fixture).trail initial) = true :=
  transform_lifts fixture initial initial_passes

theorem original_rejects_initial : fixture.eval initial = false := by decide

end MixedProjectionFixture

#print axioms MixedProjectionFixture.hidden_coordinate
#print axioms MixedProjectionFixture.retained_clauses
#print axioms MixedProjectionFixture.one_row
#print axioms MixedProjectionFixture.initial_lifts
