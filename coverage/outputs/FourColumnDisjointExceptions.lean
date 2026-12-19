import DirectNormalizedGeometry
import ResidualChoiceBundleAnchorCapacityNative
import ResidualAffineCertificateNative

namespace CanonicalResidual.Coverage.FourColumnDisjointExceptions

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal
open ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit.BundleSelection

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

/-- The nonedges inside the two three-site components join rows 0–1 and 2–3. -/
def edges : List (Nat × Nat) := [(0,10),(1,3),(2,8),(4,8),(5,6),(5,9),(7,11)]
def core : CNF Nat := edges.map (fun (u,v) => [(u,false),(v,false)])
def rows : CNF Nat := (List.range 4).map ChoiceHelly.row
def formula : CNF Nat := core ++ rows

theorem dimensions : formula.numVars = 12 ∧ rows.length = 4 ∧ core.length = 7 := by decide +kernel

def rawGraph : Instance Vertex :=
  ((List.range 4).map fun r => (List.range 3).map (r,·),
    edges.map (fun (u,v) => ((u/3,u%3),(v/3,v%3))))

def input : Input := DirectRecognition.tagged rawGraph

theorem direct_shape : DirectRecognition.recognize rawGraph = some input := by
  have check : DirectRecognition.check rawGraph = true := by decide +kernel
  simp [DirectRecognition.recognize,check,input]

theorem bundle_entry : wellGrouped input = true := by decide +kernel

def cells : Family := family input
def boards : List PairClosure.Board := PairClosure.prepare cells

theorem direct_columns :
    (Support.normalize cells).all (fun a => !a.2.isEmpty) = true ∧
    boards.all PairClosure.passes = true ∧ boards.any PairClosure.Anchor.reject = false := by
  decide +native

theorem actual_affine_column : AffineCertificate.rejects formula = false := by
  cases h : AffineCertificate.rejects formula
  · rfl
  · have model : formula.Satisfiable := ⟨fun v => (585 : Nat).testBit v, by decide +kernel⟩
    exact (AffineCertificate.rejects_sound h model).elim

-- Replays the executable matcher and its earlier choice-elimination fallback
-- on the explicit binary background. Equality with the actual #368 input
-- additionally requires the #366 and summary checks recorded separately.
theorem raw_matcher_declines : ChoiceRelaxation.preferred core rows = none := by decide +native
theorem raw_fallback_declines : ChoiceHelly.run core rows = none := by decide +native
theorem raw_two_mismatches : (ChoiceRelaxation.exceptions core
    (ChoiceMatching.tags core (ChoicePair.options rows.zipIdx))).length = 2 := by decide +native

/-- Each blocker list picks one option in each of the other three rows. It
blocks all three options of the indicated row, using three distinct components. -/
def blocking : List (List Nat) := [[3,8,10],[1,8,9],[2,5,11],[0,5,7]]

def clashes (u v : Nat) : Bool := edges.contains (u,v) || edges.contains (v,u)

theorem all_four_rows_blocked :
    ((blocking.zipIdx).all fun (bs,r) =>
      bs.map (· / 3) == (List.range 4).filter (· != r) &&
      bs.all (fun x => bs.all (fun y => !clashes x y)) &&
      (List.range 3).all (fun slot => bs.any (clashes (3*r+slot)))) = true := by
  decide +kernel

end CanonicalResidual.Coverage.FourColumnDisjointExceptions

#print axioms CanonicalResidual.Coverage.FourColumnDisjointExceptions.direct_columns
#print axioms CanonicalResidual.Coverage.FourColumnDisjointExceptions.raw_two_mismatches
#print axioms CanonicalResidual.Coverage.FourColumnDisjointExceptions.all_four_rows_blocked
