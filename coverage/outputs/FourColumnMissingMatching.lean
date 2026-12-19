import FourColumnDisjointExceptions
import BicliqueSelective
import ConflictFanoutGap

namespace CanonicalResidual.Coverage.FourColumnMissingMatching

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal
open ConflictTransversal.ClassRelaxation

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

/-- Nonrectangular color components: remove the corner between rows `c` and
`3+c` in color lane `c`. No new encoding is used. -/
def edges : List (Nat × Nat) :=
  (List.range 9).flatMap fun u => ((List.range 3).filter (fun j => u / 3 != u % 3 || j != u % 3)).map
    (fun j => (u,9+3*j+u%3))
def core : CNF Nat := edges.map (fun (u,v) => [(u,false),(v,false)])
def rows : CNF Nat := (List.range 6).map ChoiceHelly.row
def formula : CNF Nat := core ++ rows
def rawGraph : Instance Vertex :=
  ((List.range 6).map fun r => (List.range 3).map (r,·),
    edges.map (fun (u,v) => ((u/3,u%3),(v/3,v%3))))

theorem dimensions : rawGraph.1.length = 6 ∧ rawGraph.1.flatten.length = 18 ∧ rawGraph.2.length = 24 :=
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
def selective : CNF Nat := (BicliqueAuto.Selective.make formula).getD []

theorem selective_biclique_hits : BicliqueAuto.Selective.make formula = some selective := by
  have ok : (BicliqueAuto.Selective.make formula).isSome = true := by decide +kernel
  cases e : BicliqueAuto.Selective.make formula with
  | none => simp [e] at ok
  | some g => simp [selective,e]

theorem model : formula.Satisfiable :=
  ⟨fun v => if v < 9 then v%3 == 0 else v%3 == 1, by decide +kernel⟩

theorem affine_declines : AffineCertificate.rejects formula = false := by
  cases h : AffineCertificate.rejects formula
  · rfl
  · exact (AffineCertificate.rejects_sound h model).elim

end CanonicalResidual.Coverage.FourColumnMissingMatching

#print axioms CanonicalResidual.Coverage.FourColumnMissingMatching.raw_shape_entry_declines
#print axioms CanonicalResidual.Coverage.FourColumnMissingMatching.full_biclique_declines
#print axioms CanonicalResidual.Coverage.FourColumnMissingMatching.selective_biclique_hits
