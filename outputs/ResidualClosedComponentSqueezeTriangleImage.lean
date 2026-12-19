import ResidualClosedComponentSqueezePort
import ResidualScopeGuardStarTriangleFreeDetach

/-! After both component passes, the old hard encoding retains only its witness constraints. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget pad)
open LinearEncoding (Indexed)

set_option maxHeartbeats 2200000

local notation "shrink" => ClosedComponentSqueeze.normalize

theorem normalize_removes_all_sites {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (injective : Function.Injective name) (shown : Presented g f raw name)
    {cap : Nat} (fits : g.formula.numVars ≤ cap) {s : Site} (seen : s ∈ sites f) :
    port g name s ∉ (shrink cap raw).vars ∧ ∀ v ∈ interior g name s,v ∉ (shrink cap raw).vars := by
  obtain ⟨size,active,_,yes,no⟩ := port_pocket injective shown seen fits
  exact ClosedComponentSqueeze.normalize_removes_forced_pocket size active yes
    (by simpa only [Bool.not_not] using no)

theorem wide_residual_is_source_core {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (injective : Function.Injective name) (shown : Presented g f raw name)
    {cap : Nat} (fits : g.formula.numVars ≤ cap)
    {r : Clause Nat} (kept : r ∈ shrink cap raw) (wide : 2 < r.length) :
    ∃ p ∈ f.zipIdx, r.Perm ((core p).relabel name) := by
  have nonempty : r ≠ [] := fun empty => by simp [empty] at wide
  obtain ⟨before,prior,sub⟩ := ClosedComponentSqueeze.normalize_origin kept nonempty
  obtain ⟨printed,present,reordered⟩ := shown.1 before prior
  obtain ⟨q,original,rfl⟩ := List.mem_map.mp present
  rcases List.mem_append.mp original with skeletonRow | inPad
  · rcases List.mem_append.mp skeletonRow with inCore | inLink
    · obtain ⟨p,site,rfl⟩ := List.mem_map.mp inCore
      have length : before.length = 3 := reordered.length_eq.trans rfl
      have eq : r.length = before.length := by
        have count := sub.length_le
        omega
      exact ⟨p,site,(sub.eq_of_length eq) ▸ reordered⟩
    · obtain ⟨s,seen,rfl⟩ := List.mem_map.mp inLink
      have length : before.length = 3 := reordered.length_eq.trans rfl
      have eq : r.length = before.length := by
        have count := sub.length_le
        omega
      have portLit : (port g name s,g.port.2) ∈ (link g s).relabel name := by
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have survives : (port g name s,g.port.2) ∈ r :=
        (sub.eq_of_length eq).symm ▸ reordered.mem_iff.mpr portLit
      exact ((normalize_removes_all_sites injective shown fits seen).1
        (CNF.mem_vars.mpr ⟨r,kept,g.port.2,survives⟩)).elim
  · obtain ⟨s,seen,padded⟩ := List.mem_flatMap.mp inPad
    obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    have owner := rename_member_pad padded (reordered.mem_iff.mp (sub.subset used))
    have active := CNF.mem_vars.mpr ⟨r,kept,l.2,used⟩
    have gone := normalize_removes_all_sites injective shown fits seen
    exact (owner.elim (fun inside => gone.2 _ inside active) (fun edge => gone.1 (edge ▸ active))).elim

theorem original_sat_of_normalized {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (injective : Function.Injective name) (shown : Presented g f raw name)
    (shape : ∀ r ∈ f,r.length = 3) (cap : Nat) :
    (shrink cap raw).Satisfiable ↔ f.Satisfiable :=
  (ClosedComponentSqueeze.normalize_sat cap raw).trans
    ((SemanticSupport.ForcedFlood.Detach.normalize_sat cap raw).symm.trans
      (normalize_source_sat injective shown shape cap))

def strippedReduction (g : Gadget) (cap : Nat) (f : CNF Nat) : CNF Nat :=
  shrink cap (Encoding.reduce g f)

attribute [local irreducible] ClosedComponentSqueeze.normalize Encoding.reduce in
theorem stripped_reduction_poly (g : Gadget) (cap : Nat) :
    ComputableInPolyTime (strippedReduction g cap) encCNF encCNF := by
  have machine := (ClosedComponentSqueeze.normalize_poly cap).comp (Encoding.reduce_poly g)
  exact machine.of_enc_eq (fun x => by rw [strippedReduction]; rfl)

theorem stripped_reduction_exact (g : Gadget) (cap : Nat) (f : CNF Nat) :
    (strippedReduction g cap f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (ClosedComponentSqueeze.normalize_sat cap _).trans (Encoding.reduce_exact g f)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage
