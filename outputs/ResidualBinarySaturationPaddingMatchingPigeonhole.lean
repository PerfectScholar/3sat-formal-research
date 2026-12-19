import ResidualBinarySaturationPaddingMatchingNative

/-! Matching refutes the same family on which exhaustive local binary
lookahead has an unbounded pin requirement. -/
namespace CanonicalResidual.LocalBinary.PaddingMatching

open Cslib.Logic.PL
open CNF (PHPExtVar)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)
open CanonicalResidual.AffineEmptyThreeEncoding.Padding (pigeonhole_shape)
open ChainMatching.Layout (sameLits sameLits_exact)
open ResolveWidth (triangleFreePigeonhole triangleFreePigeonhole_unresolved)

set_option maxHeartbeats 1000000

private theorem pigeonhole_rejects_iff (m n : Nat) : ChainMatching.reject (pigeonhole m n) = true ↔ n < m :=
  ChainMatching.extended_pigeonhole_rejects_iff (⟨Encodable.encode,Encodable.encode_injective⟩ : PHPExtVar m n ↪ Nat)

theorem pigeonhole_image_rejects_iff {g : Padding.Gadget} {m n : Nat} {raw : CNF Nat}
    (coversImage : ContainsRows raw (triangleFreePigeonhole g m n))
    (coveredByImage : ContainsRows (triangleFreePigeonhole g m n) raw) :
    rejects g raw = true ↔ n < m := by
  constructor
  · intro answer
    have hit := (Bool.and_eq_true_iff.mp answer).1
    change ChainMatching.reject (candidate raw) = true at hit
    rw [candidate_exact (pigeonhole_shape m n) coversImage coveredByImage] at hit
    exact (pigeonhole_rejects_iff m n).mp hit
  · intro crowded
    exact rejects_image (pigeonhole_shape m n) coversImage coveredByImage ((pigeonhole_rejects_iff m n).mpr crowded)

theorem pigeonhole_image_rejects (g : Padding.Gadget) {m n : Nat} (crowded : n < m) :
    run g (triangleFreePigeonhole g m n) = some false := by
  have hit := (pigeonhole_image_rejects_iff (g := g) (m := m) (n := n) (contains_self _) (contains_self _)).mpr crowded
  simp [run,hit]

def changedOrder (f : CNF Nat) : CNF Nat :=
  let changed := f.reverse.map List.reverse
  changed ++ changed

private theorem sameLits_reverse (r : Clause Nat) : sameLits r r.reverse = true :=
  (sameLits_exact ..).mpr ⟨fun _ h => List.mem_reverse.mpr h,fun _ h => List.mem_reverse.mp h⟩

private theorem survives_order_and_duplicates (f : CNF Nat) :
    ContainsRows (changedOrder f) f ∧ ContainsRows f (changedOrder f) := by
  constructor
  · intro r hr
    exact ⟨r.reverse,List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.mpr hr)),sameLits_reverse r⟩
  · intro r hr
    have mapped : r ∈ f.reverse.map List.reverse := (List.mem_append.mp hr).elim id id
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mapped
    exact ⟨s,List.mem_reverse.mp hs,(sameLits_exact ..).mpr
      ⟨fun _ h => List.mem_reverse.mp h,fun _ h => List.mem_reverse.mpr h⟩⟩

theorem reordered_image_rejects (g : Padding.Gadget) {m n : Nat} (crowded : n < m) :
    run g (changedOrder (triangleFreePigeonhole g m n)) = some false := by
  obtain ⟨forward,back⟩ := survives_order_and_duplicates (triangleFreePigeonhole g m n)
  have hit := (pigeonhole_image_rejects_iff forward back).mpr crowded
  simp [run,hit]

theorem strict_gain (g : Padding.Gadget) {m n : Nat} (crowded : n < m) (wide : 5 < n) :
    ThreePin.run (triangleFreePigeonhole g m n) = none ∧
      run g (triangleFreePigeonhole g m n) = some false :=
  ⟨triangleFreePigeonhole_unresolved g crowded wide,pigeonhole_image_rejects g crowded⟩

theorem seven_pigeons_six_holes (g : Padding.Gadget) :
    ThreePin.run (triangleFreePigeonhole g 7 6) = none ∧
      run g (triangleFreePigeonhole g 7 6) = some false ∧
      run g (changedOrder (triangleFreePigeonhole g 7 6)) = some false :=
  ⟨(strict_gain g (by decide) (by decide)).1,
    (strict_gain g (by decide) (by decide)).2,reordered_image_rejects g (by decide)⟩

#print axioms pigeonhole_image_rejects_iff
#print axioms reordered_image_rejects
#print axioms strict_gain
#print axioms seven_pigeons_six_holes

end CanonicalResidual.LocalBinary.PaddingMatching
