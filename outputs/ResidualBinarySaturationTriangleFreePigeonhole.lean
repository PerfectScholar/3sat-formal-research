import ResidualBinarySaturationResolveWidthEntry
import ResidualScopeGuardStarTriangleFreeResolutionWidth
import ResidualAffineEmptyThreePaddingPigeonhole

/-! Extended pigeonhole formulas retain their width lower bound after
padding to triangle-free linear exact 3-CNF. -/
namespace CanonicalResidual.LocalBinary.ResolveWidth

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls
  (pigeonhole pigeonhole_unsat)
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
  (rejectCore)
open CanonicalResidual.AffineEmptyThreeEncoding.Padding
  (padded padded_shape padded_satisfiable padded_width_back pigeonhole_shape)

set_option maxHeartbeats 1100000

def triangleFreePigeonhole (g : Padding.Gadget) (m n : Nat) : CNF Nat :=
  Encoding.encode g (padded (pigeonhole m n))

private theorem source_width (m n : Nat) : ∀ r ∈ padded (pigeonhole m n), r.length = 3 :=
  fun r hr => (padded_shape (pigeonhole_shape m n) r hr).1

theorem triangleFreePigeonhole_shape (g : Padding.Gadget) (m n : Nat) :
    Padding.Shape (triangleFreePigeonhole g m n) :=
  Encoding.encode_shape g (padded_shape (pigeonhole_shape m n))

theorem triangleFreePigeonhole_unsat (g : Padding.Gadget) {m n : Nat} (crowded : n < m) :
    ¬ (triangleFreePigeonhole g m n).Satisfiable :=
  fun hit => pigeonhole_unsat crowded ((padded_satisfiable _).mp
    ((Encoding.encode_exact g (source_width m n)).mp hit))

theorem triangleFreePigeonhole_width (g : Padding.Gadget) {m n w : Nat} (three : 3 ≤ w)
    (proof : (triangleFreePigeonhole g m n).RefutableInWidth w) : n ≤ w :=
  UnitCutWidth.pigeonhole_holes_le_width
    (padded_width_back three (pigeonhole_shape m n) (Encoding.encode_width_back three (source_width m n) g proof))

/-- Exhaustively checking one common set of distinct names with local
    binary saturation requires a number of pins that grows with the family. -/
theorem triangleFreePigeonhole_pins_required (g : Padding.Gadget) {m n : Nat} (many : 4 ≤ n)
    (names : List Nat) (unique : names.Nodup)
    (all : ∀ a : Nat → Bool, rejectCore
      ((triangleFreePigeonhole g m n).restrictList (names.map fun v => (v,a v))) = true) :
    n - 2 ≤ names.length := by
  have proof := exhaustive_cut_width (le_max_left 3 (names.length + 2))
    (fun r hr => ((triangleFreePigeonhole_shape g m n).1.1 r hr).1.le)
    names unique (le_max_right 3 (names.length + 2)) all
  have bound := triangleFreePigeonhole_width g (le_max_left 3 _) proof
  omega

theorem triangleFreePigeonhole_full_table_lower (g : Padding.Gadget) {m n : Nat} (many : 4 ≤ n)
    (names : List Nat) (unique : names.Nodup) (table : List (Fin names.length → Bool))
    (complete : ∀ bits, bits ∈ table)
    (accepted : ∀ bits ∈ table, rejectCore ((triangleFreePigeonhole g m n).restrictList
      (List.ofFn fun i : Fin names.length => (names[i],bits i))) = true) :
    2 ^ (n - 2) ≤ table.length := by
  have all (a : Nat → Bool) : rejectCore ((triangleFreePigeonhole g m n).restrictList
      (names.map fun v => (v,a v))) = true := by
    let bits (i : Fin names.length) := a names[i]
    have same : (List.ofFn fun i : Fin names.length => (names[i],bits i)) =
        names.map fun v => (v,a v) := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      simp [bits]
    simpa only [same] using accepted bits (complete bits)
  have nPins := triangleFreePigeonhole_pins_required g many names unique all
  exact (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) nPins).trans
    (UnitCutWidth.full_sign_table_lower table complete)

theorem triangleFreePigeonhole_unresolved (g : Padding.Gadget) {m n : Nat} (crowded : n < m)
    (many : 5 < n) : ThreePin.run (triangleFreePigeonhole g m n) = none :=
  triangle_free_width_barrier (triangleFreePigeonhole_shape g m n)
    (triangleFreePigeonhole_unsat g crowded)
    (fun proof => (Nat.not_le.mpr many) (triangleFreePigeonhole_width g (by decide) proof))

theorem exists_triangle_free_unsat_unresolved :
    ∃ f : CNF Nat, Padding.Shape f ∧ ¬ f.Satisfiable ∧
      (¬ f.RefutableInWidth 5) ∧ ThreePin.run f = none := by
  obtain ⟨g⟩ := Padding.gadget_exists
  exact ⟨triangleFreePigeonhole g 7 6,triangleFreePigeonhole_shape g 7 6,
    triangleFreePigeonhole_unsat g (by decide),
    fun proof => (by decide : ¬ 6 ≤ 5) (triangleFreePigeonhole_width g (by decide) proof),
    triangleFreePigeonhole_unresolved g (by decide) (by decide)⟩

#print axioms triangleFreePigeonhole_width
#print axioms triangleFreePigeonhole_pins_required
#print axioms triangleFreePigeonhole_full_table_lower
#print axioms triangleFreePigeonhole_unresolved
#print axioms exists_triangle_free_unsat_unresolved

end CanonicalResidual.LocalBinary.ResolveWidth
