import ResidualBatchSeparatorSchedule
import ResidualCoverageBridgeCut
import ResidualDoubleBridgeNative

/-! A two-name cut restores decomposition on the previous fixed-point family. -/
namespace CanonicalResidual.CoverageJoin

open Finset Cslib.Logic.PL Separator Phase

theorem double_shadow_scopes {g : Key} (two : 2 ∈ vars g) (three : 3 ∈ vars g)
    (zero : 0 ∈ vars g) (one : 1 ∈ vars g) :
    ∀ row ∈ BatchSeparators.shadow (double g) {0,4},
      Obligation.names row ⊆ (vars g).map even ∨ Obligation.names row ⊆ (vars g).map odd := by
  intro row found
  rw [double,joined,BatchSeparators.shadow_union,BatchSeparators.shadow_union,BatchSeparators.shadow_union] at found
  have part {e : Nat ↪ Nat} (seen : row ∈ BatchSeparators.shadow (rename e g) {0,4}) :
      Obligation.names row ⊆ (vars g).map e := by
    intro v named
    obtain ⟨s,lit⟩ := Obligation.mem_names.mp named
    have active := mem_vars.mpr ⟨row,seen,s,lit⟩
    rw [BatchSeparators.vars_shadow,vars_rename] at active
    exact (Finset.mem_sdiff.mp active).1
  have oddLive {v : Nat} (used : v ∈ vars g) : odd v ∈ (vars g).map odd := Finset.mem_map.mpr ⟨_,used,rfl⟩
  have first : BatchSeparators.shadow {bridge} {0,4} = {({(1,true),(3,true)} : Row)} := by decide
  have second : BatchSeparators.shadow {bridgeTwo} {0,4} = {({(5,true),(7,true)} : Row)} := by decide
  rcases Finset.mem_union.mp found with old | cross
  · rcases Finset.mem_union.mp old with left | tail
    · exact Or.inl (part left)
    · rcases Finset.mem_union.mp tail with right | cross
      · exact Or.inr (part right)
      · rw [first] at cross
        obtain rfl := Finset.mem_singleton.mp cross
        exact Or.inr (show ({1,3} : Finset Nat) ⊆ (vars g).map odd from
          Finset.insert_subset_iff.mpr ⟨oddLive zero,Finset.singleton_subset_iff.mpr (oddLive one)⟩)
  · rw [second] at cross
    obtain rfl := Finset.mem_singleton.mp cross
    exact Or.inr (show ({5,7} : Finset Nat) ⊆ (vars g).map odd from
      Finset.insert_subset_iff.mpr ⟨oddLive two,Finset.singleton_subset_iff.mpr (oddLive three)⟩)

theorem balanced_of_separated_shadow {f : Key} {D L R : Finset Nat}
    (apart : Disjoint L R) (sizeL : 2*L.card ≤ (vars f).card) (sizeR : 2*R.card ≤ (vars f).card)
    (parts : ∀ row ∈ BatchSeparators.shadow f D, Obligation.names row ⊆ L ∨ Obligation.names row ⊆ R) :
    BatchSeparators.Balanced f D := by
  let h := BatchSeparators.shadow f D
  intro S listed
  change S ∈ Components.blocks h at listed
  obtain ⟨v,active,rfl⟩ := Finset.mem_image.mp listed
  have cover : vars h ⊆ L ∪ R := by
    intro w live
    obtain ⟨row,hr,s,lit⟩ := mem_vars.mp live
    have named : w ∈ Obligation.names row := Obligation.mem_names.mpr ⟨s,lit⟩
    exact (parts row hr).elim (fun h => Finset.mem_union_left _ (h named))
      (fun h => Finset.mem_union_right _ (h named))
  rcases Finset.mem_union.mp (cover active) with left | right
  · exact (Nat.mul_le_mul_left _ (Finset.card_le_card (component_least (closed_side apart parts) left))).trans sizeL
  · have flip : ∀ row ∈ h, Obligation.names row ⊆ R ∨ Obligation.names row ⊆ L := fun row hr => (parts row hr).symm
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card (component_least (closed_side apart.symm flip) right))).trans sizeR

theorem double_batch_balanced (f : Key) : BatchSeparators.Balanced (double (SplitSigns.split f)) {0,4} := by
  let g := SplitSigns.split f
  have zero : 0 ∈ vars g := split_live f (by decide)
  have one : 1 ∈ vars g := split_live f (by decide)
  have sizes := (congrArg Finset.card (vars_double f)).trans (vars_joined_card g zero one)
  apply balanced_of_separated_shadow (even_odd_disjoint g) (by rw [Finset.card_map,sizes]) (by rw [Finset.card_map,sizes])
  exact double_shadow_scopes (split_live f (by decide)) (split_live f (by decide)) zero one

theorem double_batch_found (f : Key) : (BatchSeparators.choose (double (SplitSigns.split f)) 2).isSome := by
  apply BatchSeparators.choose_exists (D := {0,4}) _ (by decide) (by decide) (double_batch_balanced f)
  rw [vars_double f,vars_joined (SplitSigns.split f) (split_live f (by decide)) (split_live f (by decide))]
  apply Finset.insert_subset_iff.mpr
  exact ⟨Finset.mem_union_left _ (Finset.mem_map.mpr ⟨0,split_live f (by decide),rfl⟩),
    Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨2,split_live f (by decide),rfl⟩))⟩

theorem native_double_batch_found (f : CNF Nat) :
    (BatchSeparators.choose (encode (Obligation.preprocess (nativeDouble f))) 2).isSome := by
  rw [nativeDouble_preprocess,nativeDouble_encode]
  exact double_batch_found _

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.double_batch_balanced
#print axioms CanonicalResidual.CoverageJoin.native_double_batch_found
