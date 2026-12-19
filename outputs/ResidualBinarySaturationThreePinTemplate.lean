import ResidualBinarySaturationThreePin
import ResidualBinarySaturationTriangleFreeBarrier
import ResidualAffineDenialOrbitLocalBinaryFeedbackReplay

/-! If all three guards are false, each guarded path enables one local
shortening. Eliminating the four private starts from the eight learned
pairs rules out every assignment of the two shared endpoints. -/
namespace CanonicalResidual.LocalBinary.ThreePin.Example

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
  (Move replay replay_sound core_sound)

set_option maxRecDepth 28000
set_option maxHeartbeats 0

def guards : Scope := (0,1,2)

/-- Guards are 0–2, the two shared endpoints are 3–4, and the four starts
are 5–8. Each group of six rows gives a five-edge path and a closing row. -/
def template : CNF Nat :=
  [
    [(0,true),(5,false),(9,true)],
    [(2,true),(9,false),(10,true)],
    [(1,true),(10,false),(11,true)],
    [(0,true),(11,false),(12,true)],
    [(2,true),(12,false),(13,true)],
    [(5,false),(3,false),(13,false)],
    [(1,true),(5,true),(14,true)],
    [(2,true),(14,false),(15,true)],
    [(0,true),(15,false),(16,true)],
    [(1,true),(16,false),(17,true)],
    [(2,true),(17,false),(18,true)],
    [(5,true),(4,false),(18,false)],
    [(0,true),(6,false),(19,true)],
    [(2,true),(19,false),(20,true)],
    [(1,true),(20,false),(21,true)],
    [(0,true),(21,false),(22,true)],
    [(2,true),(22,false),(23,true)],
    [(6,false),(3,false),(23,false)],
    [(1,true),(6,true),(24,true)],
    [(2,true),(24,false),(25,true)],
    [(0,true),(25,false),(26,true)],
    [(1,true),(26,false),(27,true)],
    [(2,true),(27,false),(28,true)],
    [(6,true),(4,true),(28,false)],
    [(0,true),(7,false),(29,true)],
    [(2,true),(29,false),(30,true)],
    [(1,true),(30,false),(31,true)],
    [(0,true),(31,false),(32,true)],
    [(2,true),(32,false),(33,true)],
    [(7,false),(3,true),(33,false)],
    [(1,true),(7,true),(34,true)],
    [(2,true),(34,false),(35,true)],
    [(0,true),(35,false),(36,true)],
    [(1,true),(36,false),(37,true)],
    [(2,true),(37,false),(38,true)],
    [(7,true),(4,false),(38,false)],
    [(0,true),(8,false),(39,true)],
    [(2,true),(39,false),(40,true)],
    [(1,true),(40,false),(41,true)],
    [(0,true),(41,false),(42,true)],
    [(2,true),(42,false),(43,true)],
    [(8,false),(3,true),(43,false)],
    [(1,true),(8,true),(44,true)],
    [(2,true),(44,false),(45,true)],
    [(0,true),(45,false),(46,true)],
    [(1,true),(46,false),(47,true)],
    [(2,true),(47,false),(48,true)],
    [(8,true),(4,true),(48,false)]
  ]

def trace : List Move :=
  [
    ⟨(5,false),(3,false),(13,false),0⟩,
    ⟨(5,true),(4,false),(18,false),0⟩,
    ⟨(6,false),(3,false),(23,false),0⟩,
    ⟨(6,true),(4,true),(28,false),0⟩,
    ⟨(7,false),(3,true),(33,false),0⟩,
    ⟨(7,true),(4,false),(38,false),0⟩,
    ⟨(8,false),(3,true),(43,false),0⟩,
    ⟨(8,true),(4,true),(48,false),0⟩
  ]

theorem template_shape : Padding.Shape template :=
  ((Encoding.shapeCheck_exact template).mp (by decide +kernel)).1

theorem template_marks :
    (template.all fun r =>
      (r.all fun l => r.all fun k => decide (3 ≤ l.1) || decide (3 ≤ k.1) || (l.1 == k.1)) &&
      (r.all fun l => decide (l.1 < 49))) = true := by
  decide +kernel

theorem initial_binary_live :
    ((start (template.restrictList (pins guards (false,false,false)))).1).eval (fun _ => true) = true := by
  decide +kernel

theorem template_replay_zero :
    replay (template.restrictList (pins guards (false,false,false))) trace 3 = true := by
  decide +kernel

theorem template_rejects_zero : rejectsOn template guards (false,false,false) = true :=
  replay_sound template_replay_zero

private def highWires : Bits → List Nat
  | (false,false,true) => [14,24,34,44]
  | (false,true,false) => []
  | (false,true,true) => []
  | (true,false,false) => [14,15,24,25,34,35,44,45]
  | (true,false,true) => [14,24,34,44]
  | (true,true,false) => []
  | (true,true,true) => []
  | (false,false,false) => []

private def witness (bits : Bits) (v : Nat) : Bool :=
  if v = 0 then bits.1 else if v = 1 then bits.2.1 else if v = 2 then bits.2.2 else
    (highWires bits).contains v

theorem control_projection (b : Bits) : (template.restrictList (pins guards b)).Satisfiable ↔
    b.1 = true ∨ b.2.1 = true ∨ b.2.2 = true := by
  obtain ⟨a,b,c⟩ := b
  cases a <;> cases b <;> cases c
  · have dead := core_sound template_rejects_zero
    simpa using dead
  all_goals simp only [Bool.false_eq_true,or_false,or_true,iff_true]
  · exact ⟨witness (false,false,true),by decide +kernel⟩
  · exact ⟨witness (false,true,false),by decide +kernel⟩
  · exact ⟨witness (false,true,true),by decide +kernel⟩
  · exact ⟨witness (true,false,false),by decide +kernel⟩
  · exact ⟨witness (true,false,true),by decide +kernel⟩
  · exact ⟨witness (true,true,false),by decide +kernel⟩
  · exact ⟨witness (true,true,true),by decide +kernel⟩

#print axioms template_shape
#print axioms template_marks
#print axioms initial_binary_live
#print axioms template_replay_zero
#print axioms template_rejects_zero
#print axioms control_projection

end CanonicalResidual.LocalBinary.ThreePin.Example
