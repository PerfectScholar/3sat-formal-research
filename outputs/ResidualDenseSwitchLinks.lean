import ResidualDenseSwitchRecovery
import ResidualDenseRecoveryBlocks

/-! Link clauses expose the support and sign information that survives switching. -/
namespace CanonicalResidual.DenseSwitchRecovery

open Cslib.Logic.PL DistinctSupports
open DenseRecovery (Image RowEq image_row image_row_back image_names image_live
  mapped_name_iff mapped_lit_iff)
open DenseCore (complete shift link pairSign)
open SignedAttachments (attach address address_occurs)
open SignedPropagationSubstitution (signedValue)

/-- Undoing the switches gives a presentation of the dense image. -/
abbrev Switched (g f : CNF Nat) (ρ : Nat → Nat) (σ : Nat → Bool) : Prop :=
  Image (PolarityChange.formula σ g) f ρ

@[simp] theorem flip_twice (b k : Bool) : signedValue (signedValue b k) k = b := by
  cases k <;> simp [signedValue]

theorem phase_injective (k : Bool) : Function.Injective (fun b => signedValue b k) := by
  intro u v eq
  simpa only [flip_twice] using congrArg (fun b => signedValue b k) eq

private theorem lit_polarity (σ : Nat → Bool) (r : Clause Nat) (v : Nat) (b : Bool) :
    (v,b) ∈ PolarityChange.row σ r ↔ (v,signedValue b (σ v)) ∈ r := by
  constructor
  · intro hit
    obtain ⟨⟨u,c⟩,used,same⟩ := List.mem_map.mp hit
    have name : u = v := congrArg Prod.fst same
    subst u
    have bit : signedValue c (σ v) = b := congrArg Prod.snd same
    have changed := congrArg (fun z => signedValue z (σ v)) bit
    simp only [flip_twice] at changed
    exact changed ▸ used
  · intro hit
    apply List.mem_map.mpr
    exact ⟨(v,signedValue b (σ v)),hit,by simp [PolarityChange.lit]⟩

theorem linkPhase_polarity (σ : Nat → Bool) (f : CNF Nat) (h u v : Nat) (s : Bool) :
    linkPhase (PolarityChange.formula σ f) h s u v =
      linkPhase f h (signedValue s (σ h)) u v := by
  apply Bool.eq_iff_iff.mpr
  rw [linkPhase_iff,linkPhase_iff]
  constructor
  · rintro ⟨uh,vh,apart,q,hq,bit,first,second⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact ⟨uh,vh,apart,r,hr,(lit_polarity ..).mp bit,
      (hasName_polarity σ r u) ▸ first,(hasName_polarity σ r v) ▸ second⟩
  · rintro ⟨uh,vh,apart,r,hr,bit,first,second⟩
    refine ⟨uh,vh,apart,PolarityChange.row σ r,List.mem_map_of_mem hr,
      (lit_polarity ..).mpr bit,?_,?_⟩
    · rwa [hasName_polarity]
    · rwa [hasName_polarity]

theorem triangle_polarity (σ : Nat → Bool) (f : CNF Nat) (h : Nat) (s : Bool) :
    triangle (PolarityChange.formula σ f) h s = triangle f h (signedValue s (σ h)) := by
  have names : (PolarityChange.formula σ f).distinctVars = f.distinctVars := by
    simp [CNF.distinctVars,PolarityChange.vars_formula]
  unfold triangle
  simp only [names,linkPhase_polarity]

theorem observed_lit {ρ : Nat → Nat} (inj : Function.Injective ρ) {σ : Nat → Bool}
    {r raw : Clause Nat} (same : RowEq (PolarityChange.row σ r) (raw.relabel ρ)) (v : Nat) (b : Bool) :
    (ρ v,b) ∈ r ↔ (v,signedValue b (σ (ρ v))) ∈ raw := by
  have changed := lit_polarity σ r (ρ v) (signedValue b (σ (ρ v)))
  rw [flip_twice] at changed
  exact changed.symm.trans (mapped_lit_iff inj same _ _)

theorem observed_name {ρ : Nat → Nat} (inj : Function.Injective ρ) {σ : Nat → Bool}
    {r raw : Clause Nat} (same : RowEq (PolarityChange.row σ r) (raw.relabel ρ)) (v : Nat) :
    DenseRecovery.hasName (ρ v) r = true ↔ v ∈ support raw := by
  rw [← hasName_polarity σ r (ρ v)]
  exact mapped_name_iff inj same v

theorem switched_row {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (view : Switched g f ρ σ) {r : Clause Nat} (hr : r ∈ g) :
    ∃ raw ∈ complete f, RowEq (PolarityChange.row σ r) (raw.relabel ρ) :=
  image_row view (List.mem_map_of_mem hr)

theorem switched_row_back {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (view : Switched g f ρ σ) {raw : Clause Nat} (hr : raw ∈ complete f) :
    ∃ r ∈ g, RowEq (PolarityChange.row σ r) (raw.relabel ρ) := by
  obtain ⟨changed,used,same⟩ := image_row_back view hr
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp used
  exact ⟨r,mem,same⟩

theorem switched_names {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (view : Switched g f ρ σ) {w : Nat} (used : w ∈ g.vars) :
    w = ρ 0 ∨ ∃ u ∈ (attach f).vars, w = ρ (shift u) := by
  apply image_names view
  rwa [PolarityChange.vars_formula]

theorem switched_live {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (view : Switched g f ρ σ) {u : Nat} (used : u ∈ (attach f).vars) :
    ρ (shift u) ∈ g.vars := by
  simpa only [PolarityChange.vars_formula] using image_live view (DenseCore.shift_occurs used)

theorem raw_link {f : CNF Nat} {r : Clause Nat} {b : Bool} (hr : r ∈ complete f)
    (hub : (0,b) ∈ r) :
    ∃ u ∈ (attach f).vars, ∃ v ∈ (attach f).vars, u < v ∧ r = link u v := by
  rcases DenseCore.row_cases hr with core | lk
  · have live : 0 ∈ (DenseCore.core f).vars := CNF.mem_vars.mpr ⟨r,core,b,hub⟩
    rw [DenseCore.core_vars] at live
    obtain ⟨u,_,eq⟩ := List.mem_map.mp live
    exact (DenseCore.shift_ne_zero u eq).elim
  · exact lk

theorem linkPhase_image {g f : CNF Nat} {ρ : Nat → Nat} {σ : Nat → Bool}
    (inj : Function.Injective ρ) (view : Switched g f ρ σ) {u v : Nat}
    (hu : u ∈ (attach f).vars) (hv : v ∈ (attach f).vars) (s : Bool) :
    linkPhase g (ρ 0) s (ρ (shift u)) (ρ (shift v)) = true ↔
      u ≠ v ∧ s = signedValue (pairSign u v) (σ (ρ 0)) := by
  rw [linkPhase_iff]
  constructor
  · rintro ⟨_,_,diff,r,hr,rawHub,rawU,rawV⟩
    have apart : u ≠ v := fun eq => diff (congrArg (ρ ∘ shift) eq)
    refine ⟨apart,?_⟩
    obtain ⟨q,hq,same⟩ := switched_row view hr
    have hub := (observed_lit inj same 0 s).mp rawHub
    have first := (observed_name inj same (shift u)).mp rawU
    have second := (observed_name inj same (shift v)).mp rawV
    obtain ⟨x,_,y,_,_,rfl⟩ := raw_link hq hub
    have sign := (DenseCore.mem_link.mp hub).1
    have pull := congrArg (fun b => signedValue b (σ (ρ 0))) sign
    rw [flip_twice] at pull
    simp [DenseCore.link_support,DenseCore.shift_injective.eq_iff] at first second
    rcases first with rfl | rfl <;> rcases second with rfl | rfl
    · contradiction
    · exact pull
    · rw [DenseCore.pairSign_comm]; exact pull
    · contradiction
  · rintro ⟨apart,rfl⟩
    obtain ⟨r,hr,same⟩ := switched_row_back view (DenseCore.link_used hu hv apart)
    refine ⟨fun eq => DenseCore.shift_ne_zero _ (inj eq),fun eq => DenseCore.shift_ne_zero _ (inj eq),
      fun eq => apart (DenseCore.shift_injective (inj eq)),r,hr,?_,?_,?_⟩
    · apply (observed_lit inj same 0 _).mpr
      rw [flip_twice]
      exact DenseCore.mem_link.mpr ⟨rfl,Or.inl rfl⟩
    · exact (observed_name inj same (shift u)).mpr (by simp [DenseCore.link_support])
    · exact (observed_name inj same (shift v)).mpr (by simp [DenseCore.link_support])

end CanonicalResidual.DenseSwitchRecovery

#print axioms CanonicalResidual.DenseSwitchRecovery.linkPhase_image
#print axioms CanonicalResidual.DenseSwitchRecovery.triangle_polarity
