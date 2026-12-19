import ResidualBoundaryMemo
import ResidualObligationSearch

/-! Incidence components depend on clause scopes and are invariant under sign changes. -/
namespace CanonicalResidual

def scopes (f : Key) : Finset (Finset Nat) := f.image Obligation.names

theorem vars_of_scopes (f : Key) : vars f = (scopes f).biUnion id := by
  ext v
  unfold scopes vars Obligation.names
  simp only [Finset.mem_biUnion,Finset.mem_image,id_eq]
  constructor
  · rintro ⟨r,used,inRow⟩
    exact ⟨r.image Prod.fst,⟨r,used,rfl⟩,Finset.mem_image.mpr inRow⟩
  · rintro ⟨s,⟨r,used,rfl⟩,inRow⟩
    exact ⟨r,used,Finset.mem_image.mp inRow⟩

private theorem vars_touched_mono_scopes {f g : Key} (sub : scopes f ⊆ scopes g)
    (seen : Finset Nat) : vars (touched f seen) ⊆ vars (touched g seen) := by
  intro v found
  obtain ⟨r,attached,b,used⟩ := mem_vars.mp found
  obtain ⟨original,l,lit,hit⟩ := mem_touched.mp attached
  obtain ⟨q,hq,same⟩ := Finset.mem_image.mp (sub (Finset.mem_image.mpr ⟨r,original,rfl⟩))
  have includes (x : Nat) (hx : x ∈ Obligation.names r) : x ∈ Obligation.names q := same.symm ▸ hx
  obtain ⟨phase,here⟩ := Obligation.mem_names.mp (includes v (Obligation.mem_names.mpr ⟨b,used⟩))
  obtain ⟨anchor,there⟩ := Obligation.mem_names.mp (includes l.1 (Obligation.mem_names.mpr ⟨l.2,lit⟩))
  exact mem_vars.mpr ⟨q,mem_touched.mpr ⟨hq,(l.1,anchor),there,hit⟩,phase,here⟩

theorem blocks_eq_of_scopes_eq {f g : Key} (same : scopes f = scopes g) :
    Components.blocks f = Components.blocks g := by
  have growEq : Separator.grow f = Separator.grow g := by
    funext fence seen
    have names : vars (touched f seen) = vars (touched g seen) := Finset.Subset.antisymm
      (vars_touched_mono_scopes same.le seen) (vars_touched_mono_scopes same.ge seen)
    simp only [Separator.grow,names]
  have varsEq : vars f = vars g := by rw [vars_of_scopes f,vars_of_scopes g,same]
  have componentEq : Separator.component f ∅ = Separator.component g ∅ := by
    funext v
    unfold Separator.component
    rw [varsEq,growEq]
  simp only [Components.blocks,varsEq,componentEq]

theorem mem_menu_of_single_block {f : Key} {D bits : Finset Nat}
    (legal : bits ∈ BatchSeparators.legalBoundaryPhases f D)
    (listed : vars (BatchSeparators.residual f D bits) ∈
      Components.blocks (BatchSeparators.residual f D bits)) :
    BatchSeparators.residual f D bits ∈ BatchSeparators.childMenu f D := by
  let g := BatchSeparators.residual f D bits
  have nonempty_rows : (∅ : Row) ∉ g := (BatchSeparators.mem_legalBoundaryPhases.mp legal).2
  have whole : Components.part g (vars g) = g := by
    ext r
    refine ⟨fun used => (mem_touched.mp used).1,fun used => ?_⟩
    obtain ⟨⟨v,b⟩,here⟩ := Finset.nonempty_iff_ne_empty.mpr (fun eq => nonempty_rows (eq ▸ used))
    exact mem_touched.mpr ⟨used,(v,b),here,mem_vars.mpr ⟨r,used,b,here⟩⟩
  unfold BatchSeparators.childMenu
  apply Finset.mem_biUnion.mpr
  refine ⟨BatchSeparators.phaseChildren f D bits,Finset.mem_image.mpr ⟨bits,legal,rfl⟩,?_⟩
  exact Finset.mem_image.mpr ⟨vars g,listed,whole⟩

end CanonicalResidual

#print axioms CanonicalResidual.blocks_eq_of_scopes_eq
