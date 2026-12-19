import ResidualDenseRecoveryBlocks

/-! The recovered rows are precisely the source constraints on every presentation of the image. -/
namespace CanonicalResidual.DenseRecovery

open Cslib.Logic.PL DistinctSupports
open DenseCore (complete shift originalName link pairSign)
open SignedAttachments (attach address sourceName address_occurs)
open SignedPropagationSubstitution (signedValue)

private theorem relabel_twice (r : Clause Nat) (a b : Nat → Nat) :
    (r.relabel a).relabel b = r.relabel (b ∘ a) := by
  simp [Clause.relabel,List.map_map,Function.comp_def]

private theorem in_source {f : CNF Nat} {s : Clause Nat} (hs : s ∈ f) :
    s.relabel originalName ∈ complete f := by
  apply DenseCore.core_used
  rw [← core_source]
  apply List.mem_map_of_mem
  apply List.mem_map_of_mem
  exact SignedAttachments.source_row (List.mem_map_of_mem hs)

private theorem source_active {f : CNF Nat} {s : Clause Nat} (hs : s ∈ f)
    {l : Literal Nat} (hl : l ∈ s) : sourceName l.1 ∈ (attach f).vars := by
  exact address_occurs (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s,hs,l.2,hl⟩)) 5

private theorem crosses_source {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) {r s : Clause Nat} (hs : s ∈ f)
    (same : RowEq r ((s.relabel originalName).relabel ρ)) : crosses g (ρ 0) r = true := by
  rw [relabel_twice] at same
  apply (crosses_iff ..).mpr
  constructor
  · intro l hl eq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ((same l).mp hl)
    exact DenseCore.shift_ne_zero _ (inj eq)
  · intro l hl q hq apart
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((same l).mp hl)
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ((same q).mp hq)
    change sameBlock g (ρ 0) (ρ (shift (sourceName p.1))) (ρ (shift (sourceName t.1))) = false
    cases test : sameBlock g (ρ 0) (ρ (shift (sourceName p.1))) (ρ (shift (sourceName t.1))) with
    | false => rfl
    | true =>
      have block := (sameBlock_image inj view (source_active hs hp) (source_active hs ht)).mp test
      simp only [sourceName,DenseCore.address_div] at block
      exact (apart (congrArg (ρ ∘ originalName) block)).elim

private theorem blockLit {ρ : Nat → Nat} {r s : Clause Nat}
    (same : RowEq r (((PolarityChange.row DenseCore.flip s).relabel shift).relabel ρ))
    {l : Literal Nat} (hl : l ∈ s) :
    (ρ (shift l.1),signedValue l.2 (DenseCore.flip l.1)) ∈ r :=
  (same _).mpr (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hl)))

private theorem in_attached {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) {s : Clause Nat}
    (hs : s ∈ SignedAttachments.block v) {l : Literal Nat} (hl : l ∈ s) :
    l.1 ∈ (attach f).vars :=
  CNF.mem_vars.mpr ⟨s,SignedAttachments.attached_row hv hs,l.2,hl⟩

private theorem block_off {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) {v : Nat} (hv : v ∈ f.distinctVars) {r s : Clause Nat}
    (hs : s ∈ SignedAttachments.block v)
    (same : RowEq r (((PolarityChange.row DenseCore.flip s).relabel shift).relabel ρ)) :
    crosses g (ρ 0) r = false := by
  cases test : crosses g (ρ 0) r with
  | false => rfl
  | true =>
    obtain ⟨p,hp,root⟩ := support_mem.mp (SignedAttachments.block_center hs)
    obtain ⟨q,hq,small,_⟩ := SignedAttachments.block_marker hs true
    obtain ⟨i,slot⟩ := SignedAttachments.block_name hs (support_mem.mpr ⟨q,hq,rfl⟩)
    have block : p.1/6 = q.1/6 := by rw [root,slot]; simp [sourceName]
    have distinct : ρ (shift p.1) ≠ ρ (shift q.1) := by
      intro eq
      have e := congrArg (fun w : Nat => w%6) (DenseCore.shift_injective (inj eq))
      rw [root,SignedAttachments.source_mod] at e
      omega
    have conflict := (crosses_iff ..).mp test
    have on := (sameBlock_image inj view (in_attached hv hs hp) (in_attached hv hs hq)).mpr block
    have off := conflict.2 _ (blockLit same hp) _ (blockLit same hq) distinct
    rw [on] at off
    contradiction

private theorem link_off {g : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {r : Clause Nat} {u v : Nat} (same : RowEq r ((link u v).relabel ρ)) :
    crosses g (ρ 0) r = false := by
  cases test : crosses g (ρ 0) r with
  | false => rfl
  | true =>
    have on := (mapped_name_iff inj same 0).mpr (by simp [DenseCore.link_support])
    obtain ⟨l,hl,eq⟩ := (hasName_iff ..).mp on
    exact (((crosses_iff ..).mp test).1 l hl eq).elim

theorem crossingRows_image {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) : View (crossingRows g (ρ 0)) (f.relabel (ρ ∘ originalName)) := by
  constructor
  · intro r hr
    obtain ⟨live,cross⟩ := List.mem_filter.mp hr
    obtain ⟨s,hs,same⟩ := image_row view live
    rcases DenseCore.row_cases hs with core | ⟨u,_,v,_,_,rfl⟩
    · rcases core_cases core with ⟨p,hp,rfl⟩ | ⟨v,hv,q,hq,rfl⟩
      · rw [relabel_twice] at same
        exact ⟨p.relabel (ρ ∘ originalName),List.mem_map_of_mem hp,same⟩
      · have off := block_off inj view hv hq same
        rw [off] at cross
        contradiction
    · have off := link_off (g := g) inj same
      rw [off] at cross
      contradiction
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    obtain ⟨r,hr,same⟩ := image_row_back view (in_source hp)
    have cross := crosses_source inj view hp same
    rw [relabel_twice] at same
    exact ⟨r,List.mem_filter.mpr ⟨hr,cross⟩,same⟩

theorem crosses_iff_source {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) {r s : Clause Nat} (hs : s ∈ complete f) (same : RowEq r (s.relabel ρ)) :
    crosses g (ρ 0) r = true ↔ s ∈ f.relabel originalName := by
  constructor
  · intro found
    rcases DenseCore.row_cases hs with core | ⟨u,_,v,_,_,rfl⟩
    · rcases core_cases core with ⟨q,hq,rfl⟩ | ⟨v,hv,q,hq,rfl⟩
      · exact List.mem_map_of_mem hq
      · rw [block_off inj view hv hq same] at found
        contradiction
    · rw [link_off inj same] at found
      contradiction
  · intro live
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp live
    exact crosses_source inj view hq same

private theorem absent_of_ne_source {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) {u : Nat} (apart : ∀ v : Nat, originalName v ≠ u) :
    ρ u ∉ (crossingRows g (ρ 0)).vars := by
  intro live
  have used := ((crossingRows_image inj view).vars_iff _).mp live
  rw [CNF.vars_relabel] at used
  obtain ⟨v,_,eq⟩ := List.mem_map.mp used
  exact apart v (inj eq)

private theorem marker_absent {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) {u : Nat} (mark : u%6 < 5) :
    ρ (shift u) ∉ (crossingRows g (ρ 0)).vars := by
  apply absent_of_ne_source inj view
  intro v eq
  have he := congrArg (fun w : Nat => w%6) (DenseCore.shift_injective eq)
  rw [SignedAttachments.source_mod] at he
  omega

private theorem value_image {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) {u : Nat} (hu : u ∈ (attach f).vars) :
    value g (ρ 0) (ρ (shift u)) = !(DenseCore.flip u) := by
  have notHub : ρ (shift u) ≠ ρ 0 := fun eq => DenseCore.shift_ne_zero _ (inj eq)
  have spec := center_image inj view hu
  cases test : center g (ρ 0) (ρ (shift u)) with
  | false =>
    have no : u%6 ≠ 0 := by intro yes; rw [spec.mpr yes] at test; contradiction
    simp [value,test,DenseCore.flip,no]
  | true => simp [value,notHub,test,DenseCore.flip,spec.mp test]

private theorem pays_link {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) {r : Clause Nat} {u v : Nat} (hu : u ∈ (attach f).vars)
    (hv : v ∈ (attach f).vars) (same : RowEq r ((link u v).relabel ρ)) :
    pays g (crossingRows g (ρ 0)) (ρ 0) r = true := by
  apply (pays_iff ..).mpr
  cases sign : pairSign u v with
  | true =>
    have live := (mapped_lit_iff inj same 0 true).mpr (DenseCore.mem_link.mpr ⟨sign.symm,Or.inl rfl⟩)
    exact ⟨(ρ 0,true),live,absent_of_ne_source inj view (fun v => DenseCore.shift_ne_zero _),by simp [value]⟩
  | false =>
    have one (w : Nat) (hw : w ∈ (attach f).vars) (mark : w%6 = 0)
        (inLink : shift w = shift u ∨ shift w = shift v) :
        ∃ l ∈ r, l.1 ∉ (crossingRows g (ρ 0)).vars ∧ value g (ρ 0) l.1 = l.2 := by
      refine ⟨(ρ (shift w),false),(mapped_lit_iff inj same _ _).mpr
        (DenseCore.mem_link.mpr ⟨sign.symm,Or.inr inLink⟩),marker_absent inj view (by omega),?_⟩
      simp [value_image inj view hw,DenseCore.flip,mark]
    rcases ((link_negative_iff ..).mp sign).2 with left | right
    · exact one u hu left (Or.inl rfl)
    · exact one v hv right (Or.inr rfl)

theorem verified_image {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) : verified g (crossingRows g (ρ 0)) (ρ 0) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply Bool.or_eq_true_iff.mpr
  obtain ⟨s,hs,same⟩ := image_row view hr
  rcases DenseCore.row_cases hs with core | ⟨u,hu,v,hv,_,rfl⟩
  · rcases core_cases core with ⟨p,hp,rfl⟩ | ⟨v,hv,q,hq,rfl⟩
    · exact Or.inl (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hr,crosses_source inj view hp same⟩))
    · apply Or.inr
      apply (pays_iff ..).mpr
      obtain ⟨l,hl,mark,sign⟩ := SignedAttachments.block_marker hq true
      refine ⟨(ρ (shift l.1),signedValue l.2 (DenseCore.flip l.1)),blockLit same hl,
        marker_absent inj view mark,?_⟩
      simp only [value_image inj view (in_attached hv hq hl),sign,signedValue]
      cases DenseCore.flip l.1 <;> rfl
  · exact Or.inr (pays_link inj view hu hv same)

theorem recover_image {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (view : Image g f ρ) (roots : DenseCore.HasTwoRoots f) :
    ∃ out : CNF Nat, recover g = some out ∧ View out (f.relabel (ρ ∘ originalName)) := by
  refine ⟨crossingRows g (ρ 0),?_,crossingRows_image inj view⟩
  simp [recover,locate_image inj view roots,recoverAt,verified_image inj view]

end CanonicalResidual.DenseRecovery

#print axioms CanonicalResidual.DenseRecovery.recover_image
