import ResidualSignedChoiceHallMandatorySlots
import ResidualSignedChoiceCyclicSupport

/-! A connected component of two-ended shared edges has at most one spare row. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

open Relation

variable {A V K : Type*} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V] [DecidableEq K]

theorem connected_at_most_one_more_row (base : A → Finset V) (short : ∀ e,(base e).card ≤ 2) (v : V) :
    (component base v).card ≤ (inside base (component base v)).card + 1 := by
  let block := component base v
  let good (n : Nat) := ∃ rows : Finset V,rows ⊆ block ∧ v ∈ rows ∧ rows.card = n ∧
    rows.card ≤ (inside base rows).card + 1
  have first : good 1 := ⟨{v},Finset.singleton_subset_iff.mpr (mem_component.mpr .refl),
    Finset.mem_singleton_self _,by simp,by simp⟩
  have seedFits : 1 ≤ block.card := Finset.card_pos.mpr ⟨v,mem_component.mpr .refl⟩
  obtain ⟨rows,within,root,count,bound⟩ := Nat.findGreatest_spec seedFits first
  have whole : rows = block := by
    by_contra different
    have absent : ¬ block ⊆ rows := fun back => different (Finset.Subset.antisymm within back)
    obtain ⟨w,inBlock,missing⟩ := Finset.not_subset.mp absent
    obtain ⟨x,y,inRows,outRows,step⟩ := CyclicSupport.path_exits (mem_component.mp inBlock)
      (fun z => z ∈ rows) root missing
    obtain ⟨e,atX,atY⟩ := step
    have distinct : x ≠ y := fun same => outRows (same ▸ inRows)
    have edgePair : {x,y} ⊆ base e := Finset.insert_subset_iff.mpr ⟨atX,Finset.singleton_subset_iff.mpr atY⟩
    have exactPair : base e = {x,y} := (Finset.eq_of_subset_of_card_le edgePair (by
      rw [Finset.card_insert_of_notMem (by simpa using distinct),Finset.card_singleton]; exact short e)).symm
    have eInside : e ∈ inside base (insert y rows) := by
      apply mem_inside.mpr
      rw [exactPair]
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem inRows,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
    have eOutside : e ∉ inside base rows := fun yes => outRows ((mem_inside.mp yes) atY)
    have grows : insert e (inside base rows) ⊆ inside base (insert y rows) :=
      Finset.insert_subset_iff.mpr ⟨eInside,fun i used => mem_inside.mpr
        ((mem_inside.mp used).trans (Finset.subset_insert _ _))⟩
    have edgeCount := Finset.card_le_card grows
    rw [Finset.card_insert_of_notMem eOutside] at edgeCount
    have newRows : insert y rows ⊆ block := Finset.insert_subset_iff.mpr
      ⟨component_closed base v e ⟨x,atX,within inRows⟩ atY,within⟩
    have plus : (insert y rows).card = rows.card + 1 := Finset.card_insert_of_notMem outRows
    have still : good (insert y rows).card := ⟨insert y rows,newRows,Finset.mem_insert_of_mem root,rfl,by omega⟩
    have tooLarge := Nat.le_findGreatest (Finset.card_le_card newRows) still
    omega
  change block.card ≤ (inside base block).card + 1
  rwa [← whole]

omit [Fintype A] [DecidableEq A] [DecidableEq V] in
private theorem label_fibre_eq {base : A → Finset V} {label : V → K}
    (correct : classes base label) (v : V) : fibre label (label v) = component base v := by
  ext w
  exact mem_fibre.trans (Eq.comm.trans ((correct v w).trans mem_component.symm))

theorem quotient_room_at_most_one {base : A → Finset V} {label : V → K}
    (correct : classes base label) (short : ∀ e,(base e).card ≤ 2) (k : K) : room base label k ≤ 1 := by
  classical
  by_cases active : ∃ v,label v = k
  · obtain ⟨v,rfl⟩ := active
    have bound := connected_at_most_one_more_row base short v
    rw [room,label_fibre_eq correct v]
    omega
  · have empty : fibre label k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v used => active ⟨v,mem_fibre.mp used⟩
    simp [room,empty]

theorem joint_completion_has_unit_matching {I : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    {base : A → Finset V} {options : I → Bool → Finset V} {label : V → K}
    (correct : classes base label) (nonempty : ∀ i,(base i).Nonempty)
    (shortBase : ∀ i,(base i).card ≤ 2) (shortExtra : ∀ i s,(options i s).card ≤ 2)
    (baseValid : ∀ k,(inside base (fibre label k)).card ≤ (fibre label k).card)
    (thin : ∀ i s,((options i s).image label ∩ (uncovered base).image label).card ≤ 1) :
    (∃ signs : I → Bool,
      (∃ owner : A ⊕ I → V,Function.Injective owner ∧ ∀ e,owner e ∈ joined base (fun i => options i (signs i)) e) ∧
      ∀ v,∃ e,v ∈ joined base (fun i => options i (signs i)) e) ↔
    matchesRequired ((uncovered base).image label)
      (fun i => (alternatives (fun j s => (options j s).image label) i).filter (fun k => 1 ≤ room base label k)) :=
  joint_completion_iff_one_matching correct nonempty shortBase shortExtra baseValid
    (quotient_room_at_most_one correct shortBase) thin

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
