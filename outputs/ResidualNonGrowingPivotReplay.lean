import ResidualNonGrowingPivot

namespace CanonicalResidual.NonGrowingPivot.Replay

open Cslib.Logic.PL

def widthInput : CNF Nat :=
  [[(0,true),(1,true),(2,true)],
   [(0,false),(3,true),(4,true)],
   [(0,false),(5,true),(6,true)]]

def flatInput : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(2,true)],
   [(0,false),(3,true)],[(0,false),(4,true)]]

def satCore : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)],
   [(0,true),(1,true),(3,true)],[(0,false),(1,false),(3,false)],
   [(0,true),(2,true),(3,true)],[(0,false),(2,false),(3,false)],
   [(1,true),(2,true),(3,true)],[(1,false),(2,false),(3,false)]]

def unsatCore : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)],
   [(0,false),(1,true),(2,true)],[(0,false),(1,true),(2,false)],
   [(0,false),(1,false),(2,true)],[(0,false),(1,false),(2,false)]]

theorem keeps_width_four :
    BoundedPivot.admissible (widthInput,0) = false ∧ pick (normalize widthInput) = some 0 ∧
    (step (normalize widthInput)).map List.length = [4,4] := by
  decide +kernel

theorem accepts_row_count_equality :
    BoundedPivot.admissible (flatInput,0) = false ∧
    allowed (normalize flatInput,0) = true ∧
    (normalize (BoundedPivot.output (normalize flatInput,0))).length = flatInput.length ∧
    prepare flatInput = [] := by
  decide +kernel

theorem sat_core_fixed : prepare satCore = normalize satCore := by decide +kernel

theorem unsat_core_fixed : prepare unsatCore = normalize unsatCore := by decide +kernel

theorem sat_core_satisfiable : (prepare satCore).Satisfiable :=
  (prepare_sat satCore).mpr ⟨fun v => decide (v < 2),rfl⟩

theorem unsat_core_unsatisfiable : ¬ (prepare unsatCore).Satisfiable := by
  intro yes
  obtain ⟨a,h⟩ := (prepare_sat unsatCore).mp yes
  cases a0 : a 0 <;> cases a1 : a 1 <;> cases a2 : a 2 <;>
    simp [unsatCore,CNF.eval,Clause.eval,Literal.eval,a0,a1,a2] at h

end CanonicalResidual.NonGrowingPivot.Replay

#print axioms CanonicalResidual.NonGrowingPivot.Replay.keeps_width_four
#print axioms CanonicalResidual.NonGrowingPivot.Replay.accepts_row_count_equality
#print axioms CanonicalResidual.NonGrowingPivot.Replay.sat_core_satisfiable
#print axioms CanonicalResidual.NonGrowingPivot.Replay.unsat_core_unsatisfiable
