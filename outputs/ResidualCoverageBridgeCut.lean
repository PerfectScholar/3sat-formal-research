import ResidualCoverageJoinRepair
import ResidualBalancedComponents

/-! Conditioning on the left bridge name restores independent coverage. -/
namespace CanonicalResidual.CoverageJoin

open Finset Cslib.Logic.PL Separator

def bridgeResidual (bit : Bool) : Key :=
  if bit then ∅ else {({(1,true),(3,true)} : Row)}

theorem restrict_joined_zero (g : Key) (bit : Bool) :
    restrict (joined g) 0 bit =
      restrict (rename even g) 0 bit ∪ (rename odd g ∪ bridgeResidual bit) := by
  have away : 0 ∉ vars (rename odd g) := by
    rw [vars_rename]
    intro present
    obtain ⟨v,_,e⟩ := Finset.mem_map.mp present
    change 2*v+1 = 0 at e
    omega
  have result : restrict {bridge} 0 bit = bridgeResidual bit := by cases bit <;> decide
  rw [joined,restrict_union,restrict_union,restrict_absent _ _ _ away,result]

theorem closed_side {f : Key} {L R : Finset Nat} (apart : Disjoint L R)
    (parts : ∀ row ∈ f, Obligation.names row ⊆ L ∨ Obligation.names row ⊆ R) :
    IsBoundary f ∅ L := by
  intro v seen
  obtain ⟨row,within,s,lit⟩ := mem_vars.mp seen
  obtain ⟨known,k,hk,side⟩ := mem_touched.mp within
  have vNamed : v ∈ Obligation.names row := Obligation.mem_names.mpr ⟨s,lit⟩
  have shared : k.1 ∈ Obligation.names row := Obligation.mem_names.mpr ⟨k.2,hk⟩
  rcases parts row known with l | r
  · exact Finset.mem_union_left _ (l vNamed)
  · exact (Finset.disjoint_left.mp apart side (r shared)).elim

theorem bridge_balanced (g : Key) (zero : 0 ∈ vars g) (one : 1 ∈ vars g) :
    BalancedComponents.Balanced (joined g) 0 := by
  intro bit S listed
  let f := restrict (joined g) 0 bit
  let L := (vars g).map even
  let R := (vars g).map odd
  change S ∈ Components.blocks f at listed
  have parts : ∀ row ∈ f, Obligation.names row ⊆ L ∨ Obligation.names row ⊆ R := by
    intro row hr
    change row ∈ restrict (joined g) 0 bit at hr
    rw [restrict_joined_zero] at hr
    rcases Finset.mem_union.mp hr with left | tail
    · apply Or.inl
      intro v named
      obtain ⟨s,lit⟩ := Obligation.mem_names.mp named
      have live := mem_vars.mpr ⟨row,left,s,lit⟩
      change v ∈ (vars g).map even
      exact vars_rename even g ▸
        ((vars_restrict_subset (rename even g) 0 bit).trans (Finset.erase_subset _ _)) live
    rcases Finset.mem_union.mp tail with right | endRow
    · apply Or.inr
      intro v named
      obtain ⟨s,lit⟩ := Obligation.mem_names.mp named
      change v ∈ (vars g).map odd
      exact vars_rename odd g ▸ mem_vars.mpr ⟨row,right,s,lit⟩
    · cases bit
      · obtain rfl := Finset.mem_singleton.mp endRow
        apply Or.inr
        have on1 : 1 ∈ R := Finset.mem_map.mpr ⟨0,zero,rfl⟩
        have on3 : 3 ∈ R := Finset.mem_map.mpr ⟨1,one,rfl⟩
        simpa [Obligation.names] using Finset.insert_subset_iff.mpr
          ⟨on1,Finset.singleton_subset_iff.mpr on3⟩
      · exact (Finset.notMem_empty _ endRow).elim
  have cover : vars f ⊆ L ∪ R := by
    intro v hv
    obtain ⟨row,hr,s,lit⟩ := mem_vars.mp hv
    have named : v ∈ Obligation.names row := Obligation.mem_names.mpr ⟨s,lit⟩
    exact (parts row hr).elim (fun h => Finset.mem_union_left _ (h named))
      (fun h => Finset.mem_union_right _ (h named))
  have apart : Disjoint L R := even_odd_disjoint g
  have vCount : S.card ≤ (vars g).card := by
    obtain ⟨v,used,rfl⟩ := Finset.mem_image.mp listed
    rcases Finset.mem_union.mp (cover used) with l | r
    · have contained := component_least (closed_side apart parts) l
      simpa only [L,Finset.card_map] using Finset.card_le_card contained
    · have flip : ∀ row ∈ f, Obligation.names row ⊆ R ∨ Obligation.names row ⊆ L :=
        fun row hr => (parts row hr).symm
      have contained := component_least (closed_side apart.symm flip) r
      simpa only [R,Finset.card_map] using Finset.card_le_card contained
  rw [vars_joined_card g zero one]
  omega

theorem detects_bridge_cut (g : Key) (zero : 0 ∈ vars g) (one : 1 ∈ vars g) :
    (BalancedComponents.choose (joined g)).isSome := by
  apply BalancedComponents.choose_exists (v := 0) _ (bridge_balanced g zero one)
  rw [vars_joined g zero one]
  exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨0,zero,rfl⟩)

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.restrict_joined_zero
#print axioms CanonicalResidual.CoverageJoin.detects_bridge_cut
