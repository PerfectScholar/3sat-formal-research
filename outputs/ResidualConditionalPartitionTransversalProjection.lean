import ResidualConditionalPartitionTransversal

namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (rewrite rewrite_eval rewrite_width rewrite_length)
open CanonicalResidual.ProjectionWidth.CommonQuotient (mapped mapped_vars)
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice slice_exact)
open CanonicalResidual.OppositeBinaryBalance.Feedback (snapshot snapshot_exact)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull (frame_pin)

set_option maxRecDepth 9000
set_option maxHeartbeats 2600000

abbrev Residual := CNF Nat × CNF Nat

def image (s : Switch) (ks : Keys) (b : Bool) (f : CNF Nat) : CNF Nat :=
  rewrite (substAt s ks b) (f.restrict s.1 b)

def images (s : Switch) (ks : Keys) (f : CNF Nat) : Residual :=
  (image s ks false f,image s ks true f)

def Satisfiable (p : Residual) : Prop := p.1.Satisfiable ∨ p.2.Satisfiable

theorem image_eval (s : Switch) (ks : Keys) (b : Bool) (f : CNF Nat)
    (a : Assignment) (pin : a s.1 = b) :
    (image s ks b f).eval a = f.eval (SignedPropagationSubstitution.restore (substAt s ks b) a) := by
  rw [image,rewrite_eval,CNF.eval_restrict]
  congr 1
  funext v
  by_cases atGuard : v = s.1
  · subst v
    rw [Function.update_self,restore_guard,pin]
  · exact Function.update_of_ne atGuard _ _

theorem eliminated_vars {s : Switch} {ks : Keys} (ok : Valid s ks) (b : Bool)
    {f : CNF Nat} {v : Nat} (used : v ∈ (image s ks b f).vars) :
    v ≠ s.1 ∧ (v ∈ ks ∨ (v ∈ f.vars ∧ v ∉ names s)) := by
  obtain ⟨r,hr,t,lit⟩ := CNF.mem_vars.mp used
  have inMapped : r ∈ mapped (substAt s ks b) (f.restrict s.1 b) := (List.mem_filter.mp hr).1
  have appears := CNF.mem_vars.mpr ⟨r,inMapped,t,lit⟩
  obtain ⟨w,old,equal⟩ := (mapped_vars ..).mp appears
  have noGuard : w ≠ s.1 := fun eq => CNF.notMem_vars_restrict f s.1 b (eq ▸ old)
  have fin := CNF.vars_restrict_subset (List.mem_toFinset.mpr old)
  have initial : w ∈ f.vars := List.mem_toFinset.mp (Finset.mem_erase.mp fin).2
  change chosen s ks b w = v at equal
  by_cases inside : w ∈ names s
  · have retained := equal ▸ chosen_image ok b inside
    exact ⟨by simpa using (List.mem_filter.mp (ok.1 retained)).2,.inl retained⟩
  · rw [chosen_outside ok.1 b inside] at equal
    subst v
    exact ⟨noGuard,.inr ⟨initial,inside⟩⟩

theorem image_sat {s : Switch} {ks : Keys} (ok : Valid s ks) (b : Bool) (f : CNF Nat) :
    (image s ks b f).Satisfiable ↔ ∃ a,InPhase s b a ∧ f.eval a = true := by
  constructor
  · rintro ⟨a,good⟩
    let pinned := Function.update a s.1 b
    have pin : pinned s.1 = b := by simp [pinned]
    have preserved : (image s ks b f).eval pinned = true := by
      rw [← good]
      apply CNF.eval_congr
      intro v used
      exact Function.update_of_ne (eliminated_vars ok b used).1 _ _
    rw [image_eval s ks b f pinned pin] at preserved
    exact ⟨SignedPropagationSubstitution.restore (substAt s ks b) pinned,lift_phase ok b pin,preserved⟩
  · rintro ⟨a,on,good⟩
    refine ⟨a,?_⟩
    rw [image_eval s ks b f a (phase_guard on),restore_is_identity on ok.1]
    exact good

theorem images_exact {s : Switch} {ks : Keys} (ok : Valid s ks) (f : CNF Nat) :
    Satisfiable (images s ks f) ↔ ∃ a,Admits s a ∧ f.eval a = true := by
  simp only [Satisfiable,images,image_sat ok]
  constructor
  · rintro (⟨a,h,good⟩ | ⟨a,h,good⟩)
    · exact ⟨a,⟨false,h⟩,good⟩
    · exact ⟨a,⟨true,h⟩,good⟩
  · rintro ⟨a,⟨b,h⟩,good⟩
    cases b
    · exact .inl ⟨a,h,good⟩
    · exact .inr ⟨a,h,good⟩

theorem image_width {s : Switch} {ks : Keys} {b : Bool} {f : CNF Nat} {k : Nat}
    (width : ∀ r ∈ f,r.length ≤ k) : ∀ r ∈ image s ks b f,r.length ≤ k := by
  apply rewrite_width
  intro r used
  obtain ⟨src,old,_,mask⟩ := CNF.mem_restrict.mp used
  rw [← mask]
  exact (List.length_filter_le ..).trans (width src old)

theorem image_length (s : Switch) (ks : Keys) (b : Bool) (f : CNF Nat) :
    (image s ks b f).length ≤ f.length :=
  (rewrite_length ..).trans (CNF.length_restrict_le ..)

theorem snapshot_image_exact {p : Query × Nat} {s : Switch} (hit : Recovery.recoverAt p = some s)
    {ks : Keys} (ok : Valid s ks) :
    Satisfiable (images s ks p.1.2) ↔
      ∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1 a := by
  rw [images_exact ok]
  obtain ⟨_,phases⟩ := Recovery.recoverAt_models hit
  constructor
  · rintro ⟨a,⟨b,on⟩,valid⟩
    exact ⟨a,(frame_pin ((phases b a).mpr on)).2,valid⟩
  · rintro ⟨a,model⟩
    let b := a p.2
    have focused := (slice_exact p.1 p.2 b a).mpr ⟨model,rfl⟩
    have atBoard := ((snapshot_exact _ a).mpr focused).1
    exact ⟨a,⟨b,(phases b a).mp atBoard⟩,model.2⟩

end CanonicalResidual.ConditionalPartitionParity.Transversal
