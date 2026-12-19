import ResidualSameScopeAffineProjectionRealize
import ResidualSameScopePairAffineProjectionSolve
import ResidualPairEraseSemanticHardnessControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

open Cslib.Logic.PL Cslib.Complexity
open PairEraseSemantic (emptyCube liveCube emptyCube_width emptyCube_unsat liveCube_width liveCube_sat)

set_option maxRecDepth 13500
set_option maxHeartbeats 8000000

def allIndividual (ds : Denials) : Bool :=
  ds.all fun d => XORSAT.solve d && solveSummary [] ([],d)

def allExtracted (f : CNF Nat) : Bool :=
  ((shift f).zipIdx).all fun p => extract (realize (10 + p.2) p.1) == some (compiled p.1)

theorem cubes_all_records_live_and_recognized :
    allIndividual (encode emptyCube) = true ∧ allIndividual (encode liveCube) = true ∧
      allExtracted emptyCube = true ∧ allExtracted liveCube = true := by
  decide +kernel

theorem cubes_have_the_same_path_supports :
    (encode emptyCube).map (List.map AffineEquation.vars) = (encode liveCube).map (List.map AffineEquation.vars) := by
  decide +kernel

theorem cubes_joint_answers_are_opposite :
    ¬ Sat (encode emptyCube) ∧ Sat (encode liveCube) ∧
      ¬ Sat (compileFamily emptyCube) ∧ Sat (compileFamily liveCube) := by
  have no : ¬ Sat (encode emptyCube) := fun h => emptyCube_unsat ((encode_sat emptyCube_width).mp h)
  have ok : Sat (encode liveCube) := (encode_sat liveCube_width).mpr liveCube_sat
  exact ⟨no,ok,fun h => no ((compileFamily_exact emptyCube_width).mp h),(compileFamily_exact liveCube_width).mpr ok⟩

theorem malformed_input_is_detected :
    decode ([[]] : Denials) = [[]] ∧ ([[]] : Denials) ∉ language := by
  refine ⟨rfl,?_⟩
  intro h
  have bad := h.1 [] (by decide)
  have veryShort : ¬ Clause.IsExactThreeDistinct ([] : Clause Nat) := by decide
  exact veryShort bad

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

