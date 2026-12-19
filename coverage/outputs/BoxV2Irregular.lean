import CoverageBoxV2
import ConflictFanoutGap

namespace CanonicalResidual.Coverage.BoxV2Irregular

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal
open ConflictTransversal.ClassRelaxation

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

/-- Seven rows split 3+4. The first two lanes are complete. In the third
lane the three omitted corners are (0,0), (1,2), and (2,3). -/
def omissions : List (Nat × Nat) := [(0,0),(1,2),(2,3)]

def edges : List (Nat × Nat) :=
  (List.range 9).flatMap fun u =>
    ((List.range 4).filter fun j => u % 3 != 2 || !omissions.contains (u/3,j)).map
      (fun j => (u,9+3*j+u%3))

def core : CNF Nat := edges.map (fun (u,v) => [(u,false),(v,false)])
def rows : CNF Nat := (List.range 7).map ChoiceHelly.row
def formula : CNF Nat := core ++ rows
def rawGraph : Instance Vertex :=
  ((List.range 7).map fun r => (List.range 3).map (r,·),
    edges.map (fun (u,v) => ((u/3,u%3),(v/3,v%3))))

theorem dimensions : rawGraph.1.length = 7 ∧ rawGraph.1.flatten.length = 21 ∧ rawGraph.2.length = 33 :=
  by decide +kernel

theorem raw_matcher_declines : ChoiceRelaxation.preferred core rows = none := by decide +native
theorem raw_fallback_declines : ChoiceHelly.run core rows = none := by decide +native
theorem raw_mismatches :
    (ChoiceRelaxation.exceptions core (ChoiceMatching.tags core (ChoicePair.options rows.zipIdx))).length ≠ 1 :=
  by decide +native

theorem raw_shape_entry_declines : DirectRecognition.recognize rawGraph = none := by
  have check : DirectRecognition.check rawGraph = false := by decide +kernel
  simp [DirectRecognition.recognize,check]

theorem full_biclique_declines : BicliqueAuto.make formula = none := by decide +kernel
theorem selective_biclique_declines : BicliqueAuto.Selective.make formula = none := by decide +kernel

theorem model : formula.Satisfiable :=
  ⟨fun v => if v < 9 then v%3 == 0 else v%3 == 1, by decide +kernel⟩

theorem binary_live : (BinaryAffine.binaryCore formula).Satisfiable :=
  ⟨fun _ => false, by decide +kernel⟩

end CanonicalResidual.Coverage.BoxV2Irregular
