import ResidualInterfaceRename
import ResidualInterfaceSchedule

/-! Discover a side from a signed row neighborhood, then audit the crossings. -/
namespace CanonicalResidual.InterfaceSplit

open Finset Cslib.Logic.PL Phase CoverageJoin

def assembly (f X : Key) (e d : Nat ↪ Nat) : Key := rename e f ∪ (rename d f ∪ X)

private theorem recover_side {f g X : Key} {L R : Finset Nat}
    (first : vars f ⊆ L) (last : vars g ⊆ R) (apart : Disjoint L R)
    (nonlocal : ∀ row ∈ X, ¬ Obligation.names row ⊆ L)
    (empty : (∅ : Row) ∈ g → (∅ : Row) ∈ f) : localKey (f ∪ (g ∪ X)) L = f := by
  ext row
  rw [localKey,Finset.mem_filter]
  constructor
  · rintro ⟨present,inside⟩
    rcases Finset.mem_union.mp present with left | other
    · exact left
    rcases Finset.mem_union.mp other with right | crossing
    · have eq : row = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        exact Finset.disjoint_left.mp apart (inside (Obligation.mem_names.mpr ⟨l.2,hl⟩))
          (last (mem_vars.mpr ⟨row,right,l.2,hl⟩))
      exact eq.symm ▸ empty (eq ▸ right)
    · exact (nonlocal row crossing inside).elim
  · intro present
    refine ⟨Finset.mem_union_left _ present,?_⟩
    intro v hv
    obtain ⟨s,lit⟩ := Obligation.mem_names.mp hv
    exact first (mem_vars.mpr ⟨row,present,s,lit⟩)

private theorem rename_empty (e : Nat ↪ Nat) (f : Key) : (∅ : Row) ∈ rename e f ↔ (∅ : Row) ∈ f := by
  rw [mem_rename]
  constructor
  · rintro ⟨r,hr,eq⟩
    rw [Finset.map_eq_empty.mp eq] at hr
    exact hr
  · intro h
    exact ⟨∅,h,rfl⟩

theorem copy_geometry (f X : Key) (e d : Nat ↪ Nat)
    (apart : Disjoint ((vars (SplitSigns.split f)).map e) ((vars (SplitSigns.split f)).map d))
    (contained : vars X ⊆ (vars (SplitSigns.split f)).map e ∪ (vars (SplitSigns.split f)).map d)
    (crossing : ∀ row ∈ X, ¬ Obligation.names row ⊆ (vars (SplitSigns.split f)).map e ∧
      ¬ Obligation.names row ⊆ (vars (SplitSigns.split f)).map d)
    (clean : ∀ row ∈ X, (e 9,true) ∉ row) :
    let full := assembly (SplitSigns.split f) X e d
    let L := (vars (SplitSigns.split f)).map e
    let R := (vars (SplitSigns.split f)).map d
    vars full = L ∪ R ∧ (vars full \ L) = R ∧ localKey full L = rename e (SplitSigns.split f) ∧
      localKey full R = rename d (SplitSigns.split f) ∧ cone full (e 0) (e 9) true = L := by
  let base := SplitSigns.split f
  let L := (vars base).map e
  let R := (vars base).map d
  let full := assembly base X e d
  have left : vars (rename e base) = L := vars_rename _ _
  have right : vars (rename d base) = R := vars_rename _ _
  have fullNames : vars full = L ∪ R := by
    change vars (rename e base ∪ (rename d base ∪ X)) = _
    rw [vars_union,vars_union,left,right,← Finset.union_assoc,Finset.union_eq_left]
    exact contained
  have rightSide : vars full \ L = R := by
    rw [fullNames]
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨Or.inr h,fun hL => Finset.disjoint_left.mp apart hL h⟩⟩
  have onLeft : localKey full L = rename e base :=
    recover_side left.le right.le apart (fun r hr => (crossing r hr).1)
      (fun h => (rename_empty e base).mpr ((rename_empty d base).mp h))
  have onRight : localKey full (vars full \ L) = rename d base := by
    rw [rightSide]
    have comm : full = rename d base ∪ (rename e base ∪ X) := by
      simp only [full,assembly,Finset.union_left_comm]
    rw [comm]
    exact recover_side right.le left.le apart.symm (fun r hr => (crossing r hr).2)
      (fun h => (rename_empty d base).mpr ((rename_empty e base).mp h))
  have wires : SignedBroadcast (rename e base) (e 0) (e 9) true :=
    rename_broadcast e (SplitSigns.has_broadcast f true 0)
  have onCone : cone full (e 0) (e 9) true = L := by
    ext v
    constructor
    · intro used
      simp only [cone, Finset.mem_insert,Finset.mem_filter] at used
      rcases used with rfl | rfl | ⟨_,row⟩
      · exact left ▸ wires.2.1
      · exact left ▸ wires.2.2.1
      · rcases Finset.mem_union.mp row with onFirst | rest
        · exact left ▸ mem_vars.mpr ⟨_,onFirst,true,by simp [busRow]⟩
        · rcases Finset.mem_union.mp rest with onSecond | extra
          · have use : e 0 ∈ R := right ▸ mem_vars.mpr ⟨_,onSecond,true,by simp [busRow]⟩
            have start : e 0 ∈ L := left ▸ wires.2.1
            exact (Finset.disjoint_left.mp apart start use).elim
          · exact (clean _ extra (by simp [busRow])).elim
    · intro used
      by_cases first : v = e 0
      · exact Finset.mem_insert.mpr (Or.inl first)
      by_cases last : v = e 9
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl last)))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨fullNames.symm ▸ Finset.mem_union_left _ used,
          Finset.mem_union_left _ (wires.2.2.2 v (left.symm ▸ used) first last)⟩))))
  have rightLocal : localKey full R = rename d base := by
    rw [← rightSide]
    exact onRight
  exact ⟨fullNames,rightSide,onLeft,rightLocal,onCone⟩

theorem recognized_copies (f X : Key) (e d : Nat ↪ Nat)
    (apart : Disjoint ((vars (SplitSigns.split f)).map e) ((vars (SplitSigns.split f)).map d))
    (contained : vars X ⊆ (vars (SplitSigns.split f)).map e ∪ (vars (SplitSigns.split f)).map d)
    (crossing : ∀ row ∈ X, ¬ Obligation.names row ⊆ (vars (SplitSigns.split f)).map e ∧
      ¬ Obligation.names row ⊆ (vars (SplitSigns.split f)).map d)
    (covered : ∀ row ∈ X, ¬ Disjoint row ((SplitSigns.phase.map (litMap e)) ∪ (SplitSigns.phase.map (litMap d))))
    (clean : ∀ row ∈ X, (e 9,true) ∉ row) :
    let full := assembly (SplitSigns.split f) X e d
    ∃ g h, trial 8 full (cone full (e 0) (e 9) true) = some (g,h) ∧
      g ⊆ rename e (Grids.sourceRows f) ∧ h ⊆ rename d (Grids.sourceRows f) ∧
      (choose 8 full).isSome := by
  let base := SplitSigns.split f
  let L := (vars base).map e
  let R := (vars base).map d
  let full := assembly base X e d
  obtain ⟨fullNames,rightSide,onLeft,rightLocal,onCone⟩ := copy_geometry f X e d apart contained crossing clean
  have onRight : localKey full (vars full \ L) = rename d base := rightSide.symm ▸ rightLocal
  have left : vars (rename e base) = L := vars_rename _ _
  have wires : SignedBroadcast (rename e base) (e 0) (e 9) true :=
    rename_broadcast e (SplitSigns.has_broadcast f true 0)
  have pass : Phase.check 8 base SplitSigns.phase = some (candidate 8 base SplitSigns.phase) := by
    have nonempty : SplitSigns.phase.Nonempty := by decide
    simpa [SignedPlan.offer,SplitSigns.plan_split,nonempty] using SplitSigns.offer_split f
  obtain ⟨g,gCheck,gSub⟩ := check_rename e pass
  obtain ⟨h,hCheck,hSub⟩ := check_rename d pass
  have pL : SignedPlan.plan (localKey full L) = SplitSigns.phase.map (litMap e) := by
    rw [onLeft,plan_rename,SplitSigns.plan_split]
  have pR : SignedPlan.plan (localKey full (vars full \ L)) = SplitSigns.phase.map (litMap d) := by
    rw [onRight,plan_rename,SplitSigns.plan_split]
  have good : CrossCovered full L (SignedPlan.plan (localKey full L)) (SignedPlan.plan (localKey full (vars full \ L))) := by
    rw [pL,pR]
    intro r hr
    obtain ⟨old,inside⟩ := Finset.mem_sdiff.mp hr
    rw [onLeft,onRight] at inside
    rcases Finset.mem_union.mp old with first | tail
    · exact (inside (Finset.mem_union_left _ first)).elim
    · rcases Finset.mem_union.mp tail with last | across
      · exact (inside (Finset.mem_union_right _ last)).elim
      · exact covered r across
  have root : trial 8 full (cone full (e 0) (e 9) true) = some (g,h) := by
    rw [onCone]
    apply trial_of_certificates good
    · rw [pL,onLeft]
      exact gCheck
    · rw [pR,onRight]
      exact hCheck
  have sub (i : Nat ↪ Nat) : rename i (candidate 8 base SplitSigns.phase) ⊆ rename i (Grids.sourceRows f) := by
    intro row hr
    obtain ⟨r,seen,rfl⟩ := mem_rename.mp hr
    exact mem_rename.mpr ⟨r,SplitSigns.candidate_subset_source f seen,rfl⟩
  have zero : e 0 ∈ L := left ▸ wires.2.1
  have nine : e 9 ∈ L := left ▸ wires.2.2.1
  exact ⟨g,h,root,gSub.trans (sub e),hSub.trans (sub d),choose_exists
    (fullNames.symm ▸ Finset.mem_union_left _ zero)
    (fullNames.symm ▸ Finset.mem_union_left _ nine) root⟩

end CanonicalResidual.InterfaceSplit

#print axioms CanonicalResidual.InterfaceSplit.recognized_copies
