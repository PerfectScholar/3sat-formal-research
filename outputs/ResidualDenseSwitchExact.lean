import ResidualDenseSwitchLinks
import ResidualDenseRecoveryExact

/-! The triangle distinguishes the two hub phases without counting duplicate rows. -/
namespace CanonicalResidual.DenseSwitchRecovery

open Cslib.Logic.PL
open DenseRecovery (View locate recover_image link_negative_iff)
open DenseCore (complete shift link pairSign originalName)
open SignedAttachments (attach address address_occurs)
open SignedPropagationSubstitution (signedValue)

private theorem negative_triangle_impossible {u v w : Nat} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (a : pairSign u v = false) (b : pairSign u w = false) (c : pairSign v w = false) : False := by
  obtain ⟨uvBlock,um | vm⟩ := (link_negative_iff ..).mp a
  · obtain ⟨uwBlock,_⟩ := (link_negative_iff ..).mp b
    obtain ⟨_,vm | wm⟩ := (link_negative_iff ..).mp c
    · exact uv (by omega)
    · exact uw (by omega)
  · obtain ⟨uwBlock,um | wm⟩ := (link_negative_iff ..).mp b
    · exact uv (by omega)
    · exact vw (by omega)

theorem triangle_image {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (inj : Function.Injective ρ) (view : Switched g f ρ σ) (roots : DenseCore.HasTwoRoots f) (s : Bool) :
    triangle g (ρ 0) s = true ↔ s = signedValue true (σ (ρ 0)) := by
  rw [triangle_iff]
  constructor
  · rintro ⟨u,hu,v,hv,uv,w,hw,uw,vw⟩
    obtain ⟨a,ha,rfl⟩ := (switched_names view hu).resolve_left ((linkPhase_iff ..).mp uv).1
    obtain ⟨b,hb,rfl⟩ := (switched_names view hv).resolve_left ((linkPhase_iff ..).mp uv).2.1
    obtain ⟨c,hc,rfl⟩ := (switched_names view hw).resolve_left ((linkPhase_iff ..).mp uw).2.1
    obtain ⟨ab,phaseAB⟩ := (linkPhase_image inj view ha hb _).mp uv
    obtain ⟨ac,phaseAC⟩ := (linkPhase_image inj view ha hc _).mp uw
    obtain ⟨bc,phaseBC⟩ := (linkPhase_image inj view hb hc _).mp vw
    cases bit : pairSign a b
    · have equalAC := phase_injective (σ (ρ 0)) (phaseAC.symm.trans phaseAB)
      have equalBC := phase_injective (σ (ρ 0)) (phaseBC.symm.trans phaseAB)
      exact (negative_triangle_impossible ab ac bc bit (equalAC.trans bit) (equalBC.trans bit)).elim
    · rwa [bit] at phaseAB
  · rintro rfl
    obtain ⟨root,hl,_,_,_⟩ := roots
    let u := address root 1
    let v := address root 2
    let w := address root 3
    have hu := address_occurs hl 1
    have hv := address_occurs hl 2
    have hw := address_occurs hl 3
    have apart {i j : Fin 6} (neq : i ≠ j) : address root i ≠ address root j :=
      fun eq => neq (SignedAttachments.address_injective eq).2
    refine ⟨ρ (shift u),switched_live view hu,ρ (shift v),switched_live view hv,?_,
      ρ (shift w),switched_live view hw,?_,?_⟩
    · apply (linkPhase_image inj view hu hv _).mpr
      exact ⟨apart (by decide : (1 : Fin 6) ≠ 2),by simp [pairSign,DenseCore.flip]⟩
    · apply (linkPhase_image inj view hu hw _).mpr
      exact ⟨apart (by decide : (1 : Fin 6) ≠ 3),by simp [pairSign,DenseCore.flip]⟩
    · apply (linkPhase_image inj view hv hw _).mpr
      exact ⟨apart (by decide : (2 : Fin 6) ≠ 3),by simp [pairSign,DenseCore.flip]⟩

private theorem matching_before_switch {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (inj : Function.Injective ρ) (view : Switched g f ρ σ) {r : Clause Nat} (hr : r ∈ g)
    {v : Nat} {b c : Bool} (hub : (ρ 0,b) ∈ r) (other : (ρ (shift v),c) ∈ r) :
    signedValue b (σ (ρ 0)) = signedValue c (σ (ρ (shift v))) := by
  obtain ⟨raw,used,same⟩ := switched_row view hr
  have first := (observed_lit inj same 0 b).mp hub
  have second := (observed_lit inj same (shift v) c).mp other
  obtain ⟨u,_,w,_,_,rfl⟩ := raw_link used first
  exact (DenseCore.mem_link.mp first).1.trans (DenseCore.mem_link.mp second).1.symm

private theorem observed_link_pair {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (inj : Function.Injective ρ) (view : Switched g f ρ σ) {v w : Nat}
    (hv : v ∈ (attach f).vars) (hw : w ∈ (attach f).vars) (apart : v ≠ w) :
    ∃ r ∈ g, (ρ 0,signedValue (pairSign v w) (σ (ρ 0))) ∈ r ∧
      (ρ (shift v),signedValue (pairSign v w) (σ (ρ (shift v)))) ∈ r := by
  obtain ⟨r,hr,same⟩ := switched_row_back view (DenseCore.link_used hv hw apart)
  refine ⟨r,hr,?_,?_⟩
  · apply (observed_lit inj same 0 _).mpr
    rw [flip_twice]
    exact DenseCore.mem_link.mpr ⟨rfl,Or.inl rfl⟩
  · apply (observed_lit inj same (shift v) _).mpr
    rw [flip_twice]
    exact DenseCore.mem_link.mpr ⟨rfl,Or.inr (Or.inl rfl)⟩

theorem mismatch_image {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (inj : Function.Injective ρ) (view : Switched g f ρ σ) (roots : DenseCore.HasTwoRoots f)
    {v : Nat} (hv : v ∈ (attach f).vars) :
    mismatch g (ρ 0) (ρ (shift v)) = true ↔ σ (ρ 0) ≠ σ (ρ (shift v)) := by
  rw [mismatch_iff]
  constructor
  · rintro ⟨r,hr,⟨hit,other⟩ | ⟨hit,other⟩⟩
    all_goals
      have back := matching_before_switch inj view hr hit other
      intro eq
      rw [eq] at back
      have diff := phase_injective (σ (ρ (shift v))) back
      contradiction
  · intro differs
    obtain ⟨x,hx,y,hy,xy⟩ := roots
    have apart : address x 0 ≠ address y 0 := fun eq => xy (SignedAttachments.address_injective eq).1
    have next : ∃ w ∈ (attach f).vars, v ≠ w := by
      by_cases same : v = address x 0
      · exact ⟨_,address_occurs hy 0,same ▸ apart⟩
      · exact ⟨_,address_occurs hx 0,same⟩
    obtain ⟨w,hw,ne⟩ := next
    obtain ⟨r,hr,a,b⟩ := observed_link_pair inj view hv hw ne
    refine ⟨r,hr,?_⟩
    cases hub : σ (ρ 0) <;> cases var : σ (ρ (shift v)) <;>
      cases phase : pairSign v w <;> simp [hub,var,phase,signedValue] at differs a b <;>
      first | exact Or.inl ⟨a,b⟩ | exact Or.inr ⟨a,b⟩

theorem correction_image {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (inj : Function.Injective ρ) (view : Switched g f ρ σ) (roots : DenseCore.HasTwoRoots f)
    {v : Nat} (used : v ∈ g.vars) : correction g (ρ 0) v = σ v := by
  have phase := triangle_image inj view roots true
  have hub : (!triangle g (ρ 0) true) = σ (ρ 0) := by
    cases h : σ (ρ 0)
    · have yes := phase.mpr (by simp [h,signedValue])
      simp [yes]
    · cases t : triangle g (ρ 0) true
      · rfl
      · have bad := phase.mp t
        simp [h,signedValue] at bad
  rcases switched_names view used with rfl | ⟨u,hu,rfl⟩
  · simp [correction,correctionWith,hub]
  · have ne : ρ (shift u) ≠ ρ 0 := fun eq => DenseCore.shift_ne_zero _ (inj eq)
    have rel := mismatch_image inj view roots hu
    simp only [correction,correctionWith,hub,beq_iff_eq,ne,ite_false]
    cases h : σ (ρ 0) <;> cases uPhase : σ (ρ (shift u)) <;>
      cases mismatchPhase : mismatch g (ρ 0) (ρ (shift u)) <;>
      simp_all

theorem normalize_image {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (inj : Function.Injective ρ) (view : Switched g f ρ σ) (roots : DenseCore.HasTwoRoots f) :
    normalize g (ρ 0) = PolarityChange.formula σ g := by
  change PolarityChange.formula (correction g (ρ 0)) g = _
  unfold PolarityChange.formula
  apply List.map_congr_left
  intro r hr
  unfold PolarityChange.row
  apply List.map_congr_left
  intro l hl
  have live : l.1 ∈ g.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
  simp [PolarityChange.lit,correction_image inj view roots live]

theorem run_image {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (inj : Function.Injective ρ) (view : Switched g f ρ σ) (roots : DenseCore.HasTwoRoots f) :
    ∃ out : CNF Nat, run g = some out ∧ View out (f.relabel (ρ ∘ originalName)) := by
  have hub : locate g = some (ρ 0) :=
    (locate_polarity σ g).symm.trans (DenseRecovery.locate_image inj view roots)
  obtain ⟨out,runOut,relation⟩ := recover_image inj view roots
  refine ⟨out,?_,relation⟩
  simpa [run,hub,runAt,normalize_image inj view roots] using runOut

end CanonicalResidual.DenseSwitchRecovery

#print axioms CanonicalResidual.DenseSwitchRecovery.triangle_image
#print axioms CanonicalResidual.DenseSwitchRecovery.correction_image
#print axioms CanonicalResidual.DenseSwitchRecovery.run_image
