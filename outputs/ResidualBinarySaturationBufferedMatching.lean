
import ResidualBinarySaturationBufferedProjection
import ResidualBinarySaturationRelationalPortsNative
import ResidualBinarySaturationTriangleFreePigeonhole
import ResidualCompanionSquarePigeonholeMatching
import ResidualCompanionSquareRecoveryNative

namespace CanonicalResidual.LocalBinary.RelationalPorts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original)
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)
open AffineEmptyThreeEncoding.Padding (padded padded_shape pigeonhole_shape)
open ChainMatching.Layout (Arranged)
open ResolveWidth (triangleFreePigeonhole triangleFreePigeonhole_unresolved)

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

def reduced (k : Nat) (f : CNF Nat) : CNF Nat :=
  ChainMatching.Layout.layout (ChainMatching.Layout.clean
    (CompanionCollapse.collapse (CompanionSquare.contract (prepare k f))))

def rejects (k : Nat) (f : CNF Nat) : Bool := ChainMatching.reject (reduced k f)

def run (k : Nat) (f : CNF Nat) : Option Bool := if rejects k f then some false else ThreePin.run f

private theorem after_sat (f : CNF Nat) :
    (ChainMatching.Layout.layout (ChainMatching.Layout.clean
      (CompanionCollapse.collapse (CompanionSquare.contract f)))).Satisfiable ↔ f.Satisfiable :=
  (exists_congr (fun a => by rw [ChainMatching.Layout.layout_exact])).trans
    ((exists_congr (fun a => ChainMatching.Layout.clean_exact _ a)).trans
      ((CompanionCollapse.collapse_sat _).trans (CompanionSquare.contract_sat _)))

theorem rejects_sound {k : Nat} {f : CNF Nat} (hit : rejects k f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  exact ChainMatching.reject_sound hit ((after_sat _).mpr ⟨a,prepare_entails k model⟩)

theorem run_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : run k f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i check
    obtain rfl := (Option.some.inj hit).symm
    simp [rejects_sound check]
  · exact ThreePin.run_exact hit

theorem run_retains {k : Nat} {f : CNF Nat} {b : Bool} (hit : ThreePin.run f = some b) :
    run k f = some b := by
  cases h : rejects k f with
  | false => simp [run,h,hit]
  | true =>
    have verdict : b = false := Bool.eq_false_iff.mpr (fun yes =>
      rejects_sound h ((ThreePin.run_exact hit).mp yes))
    simp [run,h,verdict]

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) encCNF (encOption encBool) := by
  have view : ComputableInPolyTime (reduced k) encCNF encCNF :=
    ChainMatching.Layout.layout_poly.comp (ChainMatching.Layout.clean_poly.comp
      (CompanionCollapse.collapse_poly.comp (CompanionSquare.contract_poly.comp (prepare_poly k))))
  exact (ChainMatching.reject_poly.comp view).ite (const (some false)) ThreePin.run_poly

theorem rejects_image {g : Padding.Gadget} {k m n : Nat} (cap : (Padding.buffered g).formula.numVars ≤ k)
    (positive : 0 < n) (crowded : n < m) (name : Nat ↪ Nat) {f : CNF Nat}
    (view : Arranged f ((triangleFreePigeonhole (Padding.buffered g) m n).relabel name)) :
    rejects k f = true := by
  let sourceName : Nat ↪ Nat := ⟨name ∘ original,fun _ _ eq => by
    have code := name.injective eq
    unfold original at code
    omega⟩
  have recovered : Arranged (prepare k f) ((padded (pigeonhole m n)).relabel sourceName) :=
    prepare_arranged name (padded_shape (pigeonhole_shape m n)) cap view
  exact CompanionSquare.PigeonholeMatching.padded_crowded_rejects sourceName positive crowded recovered

theorem strict_gain (g : Padding.Gadget) {m n : Nat} (crowded : n < m) (wide : 5 < n) :
    let k := (Padding.buffered g).formula.numVars
    let raw := triangleFreePigeonhole (Padding.buffered g) m n
    ThreePin.run raw = none ∧ run k raw = some false := by
  dsimp only
  refine ⟨triangleFreePigeonhole_unresolved (Padding.buffered g) crowded wide,?_⟩
  let raw := triangleFreePigeonhole (Padding.buffered g) m n
  have relabelId : raw.relabel (id : Nat → Nat) = raw := by
    induction raw with
    | nil => rfl
    | cons r rs ih =>
      change r.relabel id :: CNF.relabel id rs = r :: rs
      rw [ih]
      have same : r.relabel id = r := by simp [Clause.relabel,Prod.map_id]
      rw [same]
  have view : Arranged raw (raw.relabel (Function.Embedding.refl Nat)) := by
    change Arranged raw (raw.relabel id)
    rw [relabelId]
    exact ⟨raw,.refl _,List.forall₂_refl _⟩
  have yes := rejects_image (le_refl (Padding.buffered g).formula.numVars) (by omega) crowded
    (Function.Embedding.refl Nat) view
  simp [run,yes,raw]

#print axioms run_exact
#print axioms run_retains
#print axioms run_poly
#print axioms rejects_image
#print axioms strict_gain

end CanonicalResidual.LocalBinary.RelationalPorts
