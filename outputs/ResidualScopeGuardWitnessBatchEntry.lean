import ResidualScopeGuardWitnessBatchImage
import ResidualScopeGuardWitnessBatchNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Detached

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PooledUnits.TriangleFree.Padding (Gadget)

set_option maxHeartbeats 1000000

theorem retract_sat (k : Nat) (f : CNF Nat) : (retract k f).Satisfiable ↔ f.Satisfiable :=
  (cleanup_sat _).trans (SemanticSupport.ForcedFlood.Detach.normalize_sat k f)

theorem retract_source_sat {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k : Nat}
    (im : Image g f raw name k) (width : ∀ r ∈ f, r.length = 3) :
    (retract k raw).Satisfiable ↔ f.Satisfiable :=
  (cleanup_sat _).trans
    (PooledUnits.TriangleFree.Encoding.DetachImage.normalize_source_sat im.inj im.presented width k)

theorem retract_width (k : Nat) {f : CNF Nat} {w : Nat}
    (narrow : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ retract k f, r.length ≤ w :=
  fun r hr => contract_width (PooledUnits.TriangleFree.Encoding.DetachImage.normalize_width k narrow)
    r ((PureSweep.sweep_sublist _).subset hr)

theorem retract_poly (k : Nat) : ComputableInPolyTime (retract k) encCNF encCNF :=
  cleanup_poly.comp (SemanticSupport.ForcedFlood.Detach.normalize_poly k)

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (PooledUnits.solve (retract k f)).orElse (fun _ => PooledUnits.TriangleFree.Encoding.DetachImage.solve k f)

theorem solve_exact {k : Nat} {f : CNF Nat} {b : Bool} (h : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : PooledUnits.solve (retract k f) with
  | none => exact PooledUnits.TriangleFree.Encoding.DetachImage.solve_exact (by simpa [solve,first] using h)
  | some x =>
    have eq : x = b := by simpa [solve,first] using h
    subst b
    exact (PooledUnits.solve_exact first).trans (retract_sat k f)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encCNF (encOption encBool) := by
  have first := PooledUnits.solve_poly.comp (retract_poly k)
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) first
    (PooledUnits.TriangleFree.Encoding.DetachImage.solve_poly k) ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq fun f => by cases h : PooledUnits.solve (retract k f) <;> simp [solve,h]

theorem solve_retains {k : Nat} {f : CNF Nat} {b : Bool}
    (old : PooledUnits.TriangleFree.Encoding.DetachImage.solve k f = some b) : solve k f = some b := by
  cases first : PooledUnits.solve (retract k f) with
  | none => simp [solve,first,old]
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr ((PooledUnits.solve_exact first).trans
      ((retract_sat k f).trans (PooledUnits.TriangleFree.Encoding.DetachImage.solve_exact old).symm))
    simp [solve,first,eq]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Detached
