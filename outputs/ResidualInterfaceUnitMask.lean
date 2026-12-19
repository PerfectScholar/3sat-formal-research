import ResidualInterfaceUnitSide
import ResidualInterfaceBridge
import ResidualInterfaceMaskNative

/-! Signed unit closure recovers both sides of the native negative mask. -/
namespace CanonicalResidual.InterfaceUnits

open Finset Cslib.Logic.PL Phase CoverageJoin InterfaceSplit

private theorem local_mono {f g : Key} (included : f ⊆ g) (L : Finset Nat) : localKey f L ⊆ localKey g L := by
  intro r used
  obtain ⟨source,inside⟩ := Finset.mem_filter.mp used
  exact Finset.mem_filter.mpr ⟨included source,inside⟩

private theorem negatives (a b v : Nat) : ∀ l ∈ negativeRow a b v, l.2 = false := by
  intro l used
  simp only [negativeRow,Finset.mem_insert,Finset.mem_singleton] at used
  rcases used with rfl | rfl | rfl <;> rfl

private theorem marked (v : Nat) : ¬ Disjoint (negativeRow 2 4 v) (fullPhase.map (litMap even)) := by
  intro apart
  exact Finset.disjoint_left.mp apart
    (by simp [negativeRow] : (2,false) ∈ negativeRow 2 4 v)
    (Finset.mem_map.mpr ⟨(1,false),by decide,rfl⟩)

theorem mask_interface (f : Key) (width : ∀ r ∈ f, 1 < r.card) :
    let full := mask (triple (SplitSigns.split f)) 2 4
    ∃ g h, trialWith marks 8 full (cone full 0 18 true) = some (g,h) ∧
      g ⊆ rename even (Grids.sourceRows f) ∧ h ⊆ rename odd (Grids.sourceRows f) ∧
      (chooseWith marks 8 full).isSome := by
  let b := SplitSigns.split f
  let base := triple b
  let full := mask base 2 4
  let L := (vars b).map even
  let R := (vars b).map odd
  let left := localKey full L
  let right := localKey full R
  let extra := (vars base).image (negativeRow 2 4)
  have sub : base ⊆ full := Finset.subset_union_left
  have aLive : 2 ∈ vars base := anchor_live f (n := 1) (by decide)
  have bLive : 4 ∈ vars base := anchor_live f (n := 2) (by decide)
  have same : vars full = vars base := mask_vars _ aLive bLive
  obtain ⟨_,oldRight,sideL,sideR,oldCone⟩ := triple_geometry f
  change vars base \ L = R at oldRight
  change localKey base L = rename even b at sideL
  change localKey base R = rename odd b at sideR
  change cone base 0 18 true = L at oldCone
  have rightSide : vars full \ L = R := by rw [same,oldRight]
  have firstScope : Disjoint L R := even_odd_disjoint b
  have pHere : (2 : Nat) ∈ L := Finset.mem_map.mpr ⟨1,split_live f (by decide),rfl⟩
  have noRight : (2 : Nat) ∉ R := fun used => Finset.disjoint_left.mp firstScope pHere used
  have toLeft : rename even b ⊆ left := sideL ▸ local_mono sub L
  have toRight : rename odd b ⊆ right := sideR ▸ local_mono sub R
  have leftNames : vars left = vars (rename even b) := by
    apply Finset.Subset.antisymm _ (BatchSeparators.active_mono toLeft)
    rw [vars_rename]
    exact local_vars _ _
  have rightNames : vars right = vars (rename odd b) := by
    apply Finset.Subset.antisymm _ (BatchSeparators.active_mono toRight)
    rw [vars_rename]
    exact local_vars _ _
  have read (S : Finset Nat) (r : Row) (seen : r ∈ localKey full S) :
      r ∈ localKey base S ∨ r ∈ extra := by
    obtain ⟨source,scope⟩ := Finset.mem_filter.mp seen
    exact (Finset.mem_union.mp source).imp_left (fun h => Finset.mem_filter.mpr ⟨h,scope⟩)
  have wrong (r : Row) (seen : r ∈ right) (used : r ∈ extra) : False := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp used
    exact noRight ((Finset.mem_filter.mp seen).2
      (Obligation.mem_names.mpr ⟨false,by simp [negativeRow]⟩))
  obtain ⟨leftPlan,g,gPass,gSub⟩ := certified_side f left even width toLeft leftNames (by
    intro r hr
    rcases read L r hr with prior | added
    · exact Or.inl (sideL ▸ prior)
    · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp added
      exact Or.inr ⟨negatives _ _ _,marked w⟩)
  obtain ⟨rightPlan,h,hPass,hSub⟩ := certified_side f right odd width toRight rightNames (by
    intro r hr
    exact Or.inl (sideR ▸ (read R r hr).resolve_right (wrong r hr)))
  have cover : CrossCovered full L (marks left) (marks right) := by
    rw [leftPlan,rightPlan]
    intro r hr
    change r ∈ full \ (left ∪ localKey full (vars full \ L)) at hr
    rw [rightSide] at hr
    obtain ⟨seen,nonlocal⟩ := Finset.mem_sdiff.mp hr
    rcases Finset.mem_union.mp seen with original | added
    · have fromBase : r ∈ base \ (localKey base L ∪ localKey base (vars base \ L)) := by
        apply Finset.mem_sdiff.mpr
        refine ⟨original,?_⟩
        rw [oldRight]
        exact fun h => nonlocal ((Finset.mem_union.mp h).elim
          (fun x => Finset.mem_union_left _ (local_mono sub L x))
          (fun x => Finset.mem_union_right _ (local_mono sub R x)))
      have both := triple_cross_hits f r fromBase
      intro away
      apply both
      refine Finset.disjoint_of_subset_right (Finset.union_subset_union ?_ ?_) away
      · exact Finset.map_subset_map.mpr full_phase_includes
      · exact Finset.map_subset_map.mpr full_phase_includes
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp added
      exact fun away => marked v (Finset.disjoint_of_subset_right Finset.subset_union_left away)
  have coneData : cone full 0 18 true = L := by
    unfold cone
    rw [same]
    simp only [full,bus_mask_iff]
    exact oldCone
  have found : trialWith marks 8 full (cone full 0 18 true) = some (g,h) := by
    rw [coneData]
    apply trialWith_of_certificates
    · simpa only [rightSide] using cover
    · exact gPass
    · simpa only [rightSide] using hPass
  have zero : 0 ∈ vars full := same.symm ▸ anchor_live f (n := 0) (by decide)
  have eighteen : 18 ∈ vars full := same.symm ▸ anchor_live f (n := 9) (by decide)
  exact ⟨g,h,found,gSub,hSub,chooseWith_exists zero eighteen found⟩

theorem native_mask_interface (f : CNF Nat) :
    (chooseWith marks 8 (encode (Obligation.preprocess (nativeMask f)))).isSome := by
  rw [nativeMask_preprocess,nativeMask_encode]
  let base := SupportBlindReduction.reduceThreeSAT f
  have width : ∀ r ∈ encode base, 1 < r.card := by
    intro r hr
    rw [GridBarrier.encoded_source_width base (SupportBlindReduction.reduceThreeSAT_shape f) r hr]
    decide
  obtain ⟨g,h,_,_,_,found⟩ := mask_interface (encode base) width
  exact found

end CanonicalResidual.InterfaceUnits

#print axioms CanonicalResidual.InterfaceUnits.mask_interface
#print axioms CanonicalResidual.InterfaceUnits.native_mask_interface
