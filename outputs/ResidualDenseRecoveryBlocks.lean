import ResidualDenseRecoveryHub

/-! Negative hub clauses give a star on each block of six coordinates. -/
namespace CanonicalResidual.DenseRecovery

open Cslib.Logic.PL DistinctSupports
open DenseCore (complete shift link pairSign)
open SignedAttachments (attach address address_occurs)

theorem link_negative_iff (u v : Nat) :
    pairSign u v = false ↔ u/6 = v/6 ∧ (u%6 = 0 ∨ v%6 = 0) := by
  by_cases marked : u % 6 = 0 <;> simp [pairSign,DenseCore.flip,marked]

theorem edge_image {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ) (view : Image g f ρ)
    {u v : Nat} (hu : u ∈ (attach f).vars) (hv : v ∈ (attach f).vars) :
    edge g (ρ 0) (ρ (shift u)) (ρ (shift v)) = true ↔ u ≠ v ∧ pairSign u v = false := by
  rw [edge_iff]
  constructor
  · rintro ⟨_,_,diff,r,hr,test,negativeRow⟩
    have different : u ≠ v := fun eq => diff (congrArg (ρ ∘ shift) eq)
    refine ⟨different,?_⟩
    obtain ⟨s,hs,same⟩ := image_row view hr
    obtain ⟨hub,hU,hV⟩ := (show hasName (ρ 0) r = true ∧ hasName (ρ (shift u)) r = true ∧
        hasName (ρ (shift v)) r = true by simpa [triple,Bool.and_eq_true,and_assoc] using test)
    have zero := (mapped_name_iff inj same 0).mp hub
    have onU := (mapped_name_iff inj same (shift u)).mp hU
    have onV := (mapped_name_iff inj same (shift v)).mp hV
    rcases DenseCore.row_cases hs with old | ⟨x,_,y,_,_,rfl⟩
    · obtain ⟨l,hl,name⟩ := support_mem.mp zero
      have live : 0 ∈ (DenseCore.core f).vars := CNF.mem_vars.mpr ⟨s,old,l.2,by simpa [← name] using hl⟩
      rw [DenseCore.core_vars] at live
      obtain ⟨a,_,bad⟩ := List.mem_map.mp live
      exact (DenseCore.shift_ne_zero a bad).elim
    · obtain ⟨⟨w,b⟩,hw,label⟩ := (hasName_iff _ _).mp hub
      change w = ρ 0 at label
      subst w
      have sign : b = false := (negative_iff _).mp negativeRow _ hw
      have rawHub := (mapped_lit_iff inj same 0 b).mp hw
      have raw : pairSign x y = false := ((DenseCore.mem_link.mp rawHub).1).symm.trans sign
      simp [DenseCore.link_support,DenseCore.shift_injective.eq_iff] at onU onV
      rcases onU with rfl | rfl <;> rcases onV with rfl | rfl
      · exact (different rfl).elim
      · exact raw
      · rw [DenseCore.pairSign_comm]; exact raw
      · exact (different rfl).elim
  · rintro ⟨different,sign⟩
    obtain ⟨r,hr,same⟩ := image_row_back view (DenseCore.link_used hu hv different)
    refine ⟨fun eq => DenseCore.shift_ne_zero _ (inj eq),fun eq => DenseCore.shift_ne_zero _ (inj eq),
      fun eq => different (DenseCore.shift_injective (inj eq)),r,hr,?_,?_⟩
    · have sup := DenseCore.link_support u v
      have h := (mapped_name_iff inj same 0).mpr (by simp [sup])
      have x := (mapped_name_iff inj same (shift u)).mpr (by simp [sup])
      have y := (mapped_name_iff inj same (shift v)).mpr (by simp [sup])
      simp [triple,h,x,y]
    · apply (negative_iff _).mpr
      intro l hl
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((same l).mp hl)
      exact (DenseCore.mem_link.mp (show (p.1,p.2) ∈ link u v from hp)).1.trans sign

private theorem zero_slot_used {f : CNF Nat} {u : Nat} (hu : u ∈ (attach f).vars) :
    address (u/6) 0 ∈ (attach f).vars := by
  obtain ⟨a,ha,i,rfl⟩ := SignedAttachments.vars_address f hu
  simpa only [DenseCore.address_div] using address_occurs ha 0

theorem sameBlock_image {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ) (view : Image g f ρ)
    {u v : Nat} (hu : u ∈ (attach f).vars) (hv : v ∈ (attach f).vars) :
    sameBlock g (ρ 0) (ρ (shift u)) (ρ (shift v)) = true ↔ u/6 = v/6 := by
  rw [sameBlock_iff]
  constructor
  · rintro (same | adjacent | ⟨w,hw,first,second⟩)
    · rw [DenseCore.shift_injective (inj same)]
    · exact ((link_negative_iff ..).mp ((edge_image inj view hu hv).mp adjacent).2).1
    · have notHub : w ≠ ρ 0 := ((edge_iff ..).mp first).2.1
      obtain ⟨x,hx,rfl⟩ := (image_names view hw).resolve_left notHub
      have a := ((link_negative_iff ..).mp ((edge_image inj view hu hx).mp first).2).1
      have b := ((link_negative_iff ..).mp ((edge_image inj view hv hx).mp second).2).1
      exact a.trans b.symm
  · intro block
    by_cases same : u = v
    · exact Or.inl (congrArg (ρ ∘ shift) same)
    let x := address (u/6) 0
    have hx : x ∈ (attach f).vars := zero_slot_used hu
    have xLive := image_live view (DenseCore.shift_occurs hx)
    have uSign : pairSign u x = false := (link_negative_iff ..).mpr
      ⟨by simp [x],Or.inr (by simp [x])⟩
    have vSign : pairSign v x = false := (link_negative_iff ..).mpr
      ⟨by simp [x,block],Or.inr (by simp [x])⟩
    by_cases ux : u = x
    · have sign : pairSign u v = false := by
        rw [DenseCore.pairSign_comm,ux]
        exact vSign
      exact Or.inr (Or.inl ((edge_image inj view hu hv).mpr ⟨same,sign⟩))
    by_cases vx : v = x
    · have sign : pairSign u v = false := by rwa [vx]
      exact Or.inr (Or.inl ((edge_image inj view hu hv).mpr ⟨same,sign⟩))
    exact Or.inr (Or.inr ⟨ρ (shift x),xLive,
      (edge_image inj view hu hx).mpr ⟨ux,uSign⟩,(edge_image inj view hv hx).mpr ⟨vx,vSign⟩⟩)

private theorem two_of_nodup {L : List Nat} (unique : L.Nodup) (count : 2 ≤ L.length) :
    ∃ x ∈ L, ∃ y ∈ L, x ≠ y := by
  cases L with
  | nil => simp at count
  | cons x tail =>
    cases tail with
    | nil => simp at count
    | cons y rest =>
      refine ⟨x,by simp,y,by simp,?_⟩
      intro eq
      exact (List.nodup_cons.mp unique).1 (by simp [eq])

private theorem count_of_two {L : List Nat} {x y : Nat} (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) :
    2 ≤ L.length := by
  by_contra! small
  have nonempty := List.length_pos_of_mem hx
  obtain ⟨z,row⟩ := List.length_eq_one_iff.mp (show L.length = 1 by omega)
  rw [row] at hx hy
  exact ne ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm)

theorem center_image {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ) (view : Image g f ρ)
    {u : Nat} (hu : u ∈ (attach f).vars) :
    center g (ρ 0) (ρ (shift u)) = true ↔ u%6 = 0 := by
  let ns := g.distinctVars.filter (edge g (ρ 0) (ρ (shift u)))
  have unique : ns.Nodup := (CNF.nodup_distinctVars g).filter _
  change decide (2 ≤ ns.length) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro large
    by_contra no
    have only (w : Nat) (hw : w ∈ ns) : w = ρ (shift (address (u/6) 0)) := by
      obtain ⟨live,hit⟩ := List.mem_filter.mp hw
      have other := (edge_iff ..).mp hit
      obtain ⟨v,hv,rfl⟩ := (image_names view (CNF.mem_distinctVars.mp live)).resolve_left other.2.1
      obtain ⟨q,mark⟩ := (link_negative_iff ..).mp ((edge_image inj view hu hv).mp hit).2
      have zero := mark.resolve_left no
      have modDiv := Nat.mod_add_div v 6
      have eq : v = address (u/6) 0 := by unfold address; simp; omega
      rw [eq]
    obtain ⟨x,hx,y,hy,apart⟩ := two_of_nodup unique large
    exact apart ((only x hx).trans (only y hy).symm)
  · intro mark
    obtain ⟨base,live,i,rfl⟩ := SignedAttachments.vars_address f hu
    let x := address base 1
    let y := address base 2
    have both (j : Fin 6) (different : i ≠ j) : ρ (shift (address base j)) ∈ ns := by
      have hv := address_occurs live j
      have link := (link_negative_iff (address base i) (address base j)).mpr ⟨by simp,Or.inl mark⟩
      have apart : address base i ≠ address base j :=
        fun h => different (SignedAttachments.address_injective h).2
      exact List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr (image_live view (DenseCore.shift_occurs hv)),
        (edge_image inj view hu hv).mpr ⟨apart,link⟩⟩
    have h0 : i.val = 0 := by simpa using mark
    have h1 : i ≠ 1 := fun h => by simp [h] at h0
    have h2 : i ≠ 2 := fun h => by simp [h] at h0
    have neq : ρ (shift x) ≠ ρ (shift y) := fun eq => (by decide : (1 : Fin 6) ≠ 2)
      (SignedAttachments.address_injective (DenseCore.shift_injective (inj eq))).2
    exact count_of_two (both 1 h1) (both 2 h2) neq

end CanonicalResidual.DenseRecovery

#print axioms CanonicalResidual.DenseRecovery.sameBlock_image
#print axioms CanonicalResidual.DenseRecovery.center_image
