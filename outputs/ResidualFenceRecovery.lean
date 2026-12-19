import ResidualFenceLinks
import AutarkyPadding

/-! The universal vertices in the hub link recover the auxiliary fence. -/
namespace CanonicalResidual.FenceLinks

open Cslib.Logic.PL AutarkyWidth DistinctSupports ScopePadding
open SignedPropagationSubstitution (signedValue)

def presentedRow (rename : Nat → Nat) (flip : Nat → Bool) (r : Clause Nat) : Clause Nat :=
  (PolarityChange.row flip r).relabel rename

/-- Membership is tracked up to literal order and independent of row multiplicity. -/
def Presents (g base : CNF Nat) (rename : Nat → Nat) (flip : Nat → Bool) : Prop :=
  (∀ r ∈ g, ∃ q ∈ base, r.Perm (presentedRow rename flip q)) ∧
  (∀ q ∈ base, ∃ r ∈ g, r.Perm (presentedRow rename flip q))

theorem presents_relabel (base : CNF Nat) (rename : Nat → Nat) (flip : Nat → Bool) :
    Presents ((PolarityChange.formula flip base).relabel rename) base rename flip := by
  constructor
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ⟨p,hp,List.Perm.refl _⟩
  · intro q hq
    exact ⟨_,List.mem_map_of_mem (List.mem_map_of_mem hq),List.Perm.refl _⟩

private theorem use_lit {rename : Nat → Nat} {flip : Nat → Bool} {q r : Clause Nat}
    (rel : r.Perm (presentedRow rename flip q)) {v b} (hv : (v,b) ∈ q) :
    (rename v,signedValue b (flip v)) ∈ r :=
  rel.mem_iff.mpr (List.mem_map_of_mem (List.mem_map_of_mem hv))

private theorem lit_origin {rename : Nat → Nat} {flip : Nat → Bool} {q r : Clause Nat}
    (rel : r.Perm (presentedRow rename flip q)) {l : Literal Nat} (hl : l ∈ r) :
    ∃ k ∈ q, l = (rename k.1,signedValue k.2 (flip k.1)) := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (rel.mem_iff.mp hl)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  exact ⟨k,hk,rfl⟩

private theorem support_iff {rename : Nat → Nat} {flip : Nat → Bool} {r q : Clause Nat}
    (inj : Function.Injective rename) (rel : r.Perm (presentedRow rename flip q)) (v : Nat) :
    rename v ∈ support r ↔ v ∈ support q := by
  constructor
  · intro h
    obtain ⟨l,hl,hv⟩ := support_mem.mp h
    obtain ⟨k,hk,rfl⟩ := lit_origin rel hl
    exact support_mem.mpr ⟨k,hk,inj hv⟩
  · intro h
    obtain ⟨⟨w,b⟩,hb,rfl⟩ := support_mem.mp h
    exact support_mem.mpr ⟨_,use_lit rel hb,rfl⟩

private theorem var_origin {g base : CNF Nat} {rename : Nat → Nat} {flip : Nat → Bool}
    (view : Presents g base rename flip) {w : Nat} (used : w ∈ g.vars) :
    ∃ v ∈ base.vars, w = rename v := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  obtain ⟨q,hq,rel⟩ := view.1 r hr
  obtain ⟨l,hl,atName⟩ := lit_origin rel hb
  exact ⟨l.1,CNF.mem_vars.mpr ⟨q,hq,l.2,hl⟩,congrArg Prod.fst atName⟩

private theorem use_var {g base : CNF Nat} {rename : Nat → Nat} {flip : Nat → Bool}
    (view : Presents g base rename flip) {v : Nat} (used : v ∈ base.vars) :
    rename v ∈ g.vars := by
  obtain ⟨q,hq,b,hb⟩ := CNF.mem_vars.mp used
  obtain ⟨r,hr,rel⟩ := view.2 q hq
  exact CNF.mem_vars.mpr ⟨r,hr,_,use_lit rel hb⟩

private theorem linked_presented {g base : CNF Nat} {rename : Nat → Nat} {flip : Nat → Bool}
    (view : Presents g base rename flip) (inj : Function.Injective rename) (h v w : Nat) :
    linked g (rename h) (rename v) (rename w) = true ↔
      ∃ q ∈ base, h ∈ support q ∧ v ∈ support q ∧ w ∈ support q := by
  rw [linked_iff]
  constructor
  · rintro ⟨r,hr,hh,hv,hw⟩
    obtain ⟨q,hq,rel⟩ := view.1 r hr
    exact ⟨q,hq,(support_iff inj rel _).mp hh,(support_iff inj rel _).mp hv,
      (support_iff inj rel _).mp hw⟩
  · rintro ⟨q,hq,hh,hv,hw⟩
    obtain ⟨r,hr,rel⟩ := view.2 q hq
    exact ⟨r,hr,(support_iff inj rel _).mpr hh,(support_iff inj rel _).mpr hv,
      (support_iff inj rel _).mpr hw⟩

private theorem aux_used_pad (k : Nat) (f : CNF Nat) {v : Nat}
    (small : v < fenceSize (autarkyCap k)) : v ∈ (autarkyPad k f).vars :=
  ((autarkyPad_retains k f).names_eq v).mpr (aux_used _ _ small)

private theorem source_used_pad (k : Nat) (f : CNF Nat) {v : Nat} (used : v ∈ f.vars) :
    renamed (autarkyCap k) v ∈ (autarkyPad k f).vars := by
  rw [(autarkyPad_retains k f).names_eq]
  obtain ⟨q,hq,b,hb⟩ := CNF.mem_vars.mp used
  exact CNF.mem_vars.mpr ⟨_,List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem hq)),b,List.mem_map_of_mem hb⟩

theorem fence_candidate {g f : CNF Nat} {k : Nat} {rename : Nat → Nat} {flip : Nat → Bool}
    (view : Presents g (autarkyPad k f) rename flip) (inj : Function.Injective rename)
    (two : ∃ x ∈ f.vars, ∃ y ∈ f.vars, x ≠ y) (w : Nat) :
    w ∈ candidate g (rename 0) ↔ ∃ v < fenceSize (autarkyCap k), w = rename v := by
  rw [mem_candidate]
  constructor
  · rintro ⟨hw,universal⟩
    obtain ⟨v,hv,rfl⟩ := var_origin view hw
    by_cases small : v < fenceSize (autarkyCap k)
    · exact ⟨v,small,rfl⟩
    · have nonhub : v ≠ 0 := by intro eq; subst v; exact small (by simp [fenceSize])
      have label : rename v ≠ rename 0 := fun eq => nonhub (inj eq)
      obtain ⟨x,hx,y,hy,neq⟩ := two
      obtain ⟨u,hu,apart⟩ : ∃ u ∈ f.vars, renamed (autarkyCap k) u ≠ v := by
        by_cases eq : renamed (autarkyCap k) x = v
        · exact ⟨y,hy,fun h => neq (renamed_injective _ (eq.trans h.symm))⟩
        · exact ⟨x,hx,eq⟩
      let z := renamed (autarkyCap k) u
      have hz : z ∈ (autarkyPad k f).vars := source_used_pad k f hu
      have large : ¬ z < fenceSize (autarkyCap k) := by simp [z,renamed]
      have z0 : z ≠ 0 := by intro eq; exact large (by simp [eq,fenceSize])
      have edge := (universal.resolve_left label) (rename z) (use_var view hz)
      rcases edge with eq | eq | edge
      · exact (z0 (inj eq)).elim
      · exact (apart (inj eq)).elim
      · have relation := (linked_presented view inj 0 v z).mp edge
        have bounds := (autarkyPad_hub_link_iff k f hv hz nonhub z0 (Ne.symm apart)).mp relation
        exact (bounds.elim small large).elim
  · rintro ⟨v,small,rfl⟩
    have hv := aux_used_pad k f small
    refine ⟨use_var view hv,?_⟩
    by_cases v0 : v = 0
    · exact Or.inl (congrArg rename v0)
    · right
      intro w hw
      obtain ⟨z,hz,rfl⟩ := var_origin view hw
      by_cases z0 : z = 0
      · exact Or.inl (congrArg rename z0)
      by_cases same : z = v
      · exact Or.inr (Or.inl (congrArg rename same))
      · exact Or.inr (Or.inr ((linked_presented view inj 0 v z).mpr
          ((autarkyPad_hub_link_iff k f hv hz v0 z0 (Ne.symm same)).mpr (Or.inl small))))

private theorem fence_value {g f : CNF Nat} {k : Nat} {rename : Nat → Nat} {flip : Nat → Bool}
    (view : Presents g (autarkyPad k f) rename flip) (inj : Function.Injective rename)
    (v : Nat) (small : v < fenceSize (autarkyCap k)) :
    value g (candidate g (rename 0),rename 0,signedValue true (flip 0)) (rename v) =
      signedValue true (flip v) := by
  unfold value GuardDiscovery.offer
  by_cases zero : v = 0
  · simp [zero]
  have different : rename v ≠ rename 0 := fun eq => zero (inj eq)
  simp only [different,ite_false]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.and_eq_true,CommonPivot.hasSign_iff]
  constructor
  · rintro ⟨r,hr,hub,lit⟩
    obtain ⟨q,hq,rel⟩ := view.1 r hr
    obtain ⟨⟨w,b⟩,hl,eq⟩ := lit_origin rel lit
    have vw : v = w := inj (congrArg Prod.fst eq)
    subst w
    have pos := autarkyPad_hub_sign hq ((support_iff inj rel 0).mp
      ((SupportBlindRecovery.touches_iff ..).mp hub)) hl zero
    have bit : true = signedValue b (flip v) := congrArg Prod.snd eq
    exact (congrArg (fun b => signedValue b (flip v)) pos).symm.trans bit.symm
  · intro bit
    obtain ⟨q,hq,hub,_,lit⟩ := autarkyPad_hub_with k f
      (aux_used_pad k f (v := 0) (by simp [fenceSize])) zero small
    obtain ⟨r,hr,rel⟩ := view.2 q hq
    refine ⟨r,hr,(SupportBlindRecovery.touches_iff ..).mpr ((support_iff inj rel 0).mpr hub),?_⟩
    simpa only [bit] using use_lit rel lit

theorem fence_plan_safe {g f : CNF Nat} {k : Nat} {rename : Nat → Nat} {flip : Nat → Bool}
    (view : Presents g (autarkyPad k f) rename flip) (inj : Function.Injective rename)
    (two : ∃ x ∈ f.vars, ∃ y ∈ f.vars, x ≠ y) :
    Autarky g (candidate g (rename 0)).toFinset
      (value g (candidate g (rename 0),rename 0,signedValue true (flip 0))) := by
  intro r hr touched
  obtain ⟨q,hq,rel⟩ := view.1 r hr
  obtain ⟨l,hl,marked⟩ := touched
  obtain ⟨m,hm,eq⟩ := lit_origin rel hl
  obtain ⟨v,hv,name⟩ := (fence_candidate view inj two l.1).mp (List.mem_toFinset.mp marked)
  have same : m.1 = v := inj ((congrArg Prod.fst eq).symm.trans name)
  obtain ⟨u,hu,small,hit⟩ := autarkyPad_fence_autarky k f q hq
    ⟨m,hm,Finset.mem_range.mpr (same.symm ▸ hv)⟩
  have within := Finset.mem_range.mp small
  refine ⟨(rename u.1,signedValue u.2 (flip u.1)),use_lit rel (b := u.2) hu,
    List.mem_toFinset.mpr ((fence_candidate view inj two _).mpr ⟨u.1,within,rfl⟩),?_⟩
  change true = u.2 at hit
  rw [fence_value view inj u.1 within,← hit]

def sourceRows (k : Nat) (f : CNF Nat) : CNF Nat := f.relabel (renamed (autarkyCap k))

theorem residual_from_source {g f : CNF Nat} {k : Nat} {rename : Nat → Nat} {flip : Nat → Bool}
    (view : Presents g (autarkyPad k f) rename flip) (inj : Function.Injective rename)
    (two : ∃ x ∈ f.vars, ∃ y ∈ f.vars, x ≠ y) {r : Clause Nat} (hr : r ∈ step g) :
    ∃ q ∈ sourceRows k f, r.Perm (presentedRow rename flip q) := by
  obtain ⟨present,avoids⟩ := UniformAutarky.mem_erase.mp hr
  obtain ⟨q,hq,rel⟩ := view.1 r present
  have hubLive := use_var view (aux_used_pad k f (v := 0) (by simp [fenceSize]))
  have included := candidate_chosen hubLive (fence_plan_safe view inj two)
  refine ⟨q,?_,rel⟩
  unfold sourceRows
  rw [← autarkyPad_filter_source]
  refine List.mem_filter.mpr ⟨hq,List.all_eq_true.mpr ?_⟩
  intro l hl
  apply decide_eq_true
  apply Nat.le_of_not_gt
  intro small
  have marked := (fence_candidate view inj two (rename l.1)).mpr ⟨l.1,small,rfl⟩
  exact avoids _ (use_lit rel (b := l.2) hl) (List.mem_toFinset.mpr (included marked))

end CanonicalResidual.FenceLinks

#print axioms CanonicalResidual.FenceLinks.fence_candidate
#print axioms CanonicalResidual.FenceLinks.residual_from_source
