import ResidualPositiveWitnessLayout
import ResidualSignedChoiceHallCoverageAnchorDoubleLinearBarrier

/-! The actual covering quotient preserves the counted layout before component removal. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.Layout

open Cslib.Logic.PL

private theorem occurs_count (f : CNF Nat) (l : Literal Nat) :
    PureSweep.occurs f l = true ↔ 0 < AutarkyProfile.occurrences f l := by
  rw [PureSweep.occurs_iff]
  constructor
  · rintro ⟨r,hr,hl⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr hl⟩)
  · intro count
    obtain ⟨r,seen⟩ := List.exists_mem_of_ne_nil (f.filter (fun r => r.contains l)) (fun empty => by
      change 0 < (f.filter (fun r => r.contains l)).length at count
      rw [empty] at count
      exact Nat.not_lt_zero 0 count)
    obtain ⟨hr,hl⟩ := List.mem_filter.mp seen
    exact ⟨r,hr,List.contains_iff_mem.mp hl⟩

theorem sweep_relabel {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) : Relation name (PureSweep.sweep f) (PureSweep.sweep g) := by
  let ok (l : Literal Nat) := PureSweep.occurs g (l.1,!l.2)
  let test (row : Finset (Literal Nat)) := row.toList.all ok
  have agrees (l : Literal Nat) : ok (rename name l) = PureSweep.occurs f (l.1,!l.2) := by
    apply Bool.eq_iff_iff.mpr
    change PureSweep.occurs g (rename name (l.1,!l.2)) = true ↔ PureSweep.occurs f (l.1,!l.2) = true
    rw [occurs_count,occurs_count,count_relabel inj layout]
  have left (r : Clause Nat) : test (r.map (rename name)).toFinset = PureSweep.keep f r := by
    apply Bool.eq_iff_iff.mpr
    simp only [test,List.all_eq_true,Finset.mem_toList,List.mem_toFinset,List.mem_map,PureSweep.keep]
    exact ⟨fun check l hl => (agrees l).symm.trans (check _ ⟨l,hl,rfl⟩),
      fun check l ⟨k,hk,equal⟩ => equal ▸ (agrees k).trans (check k hk)⟩
  have right (r : Clause Nat) : test r.toFinset = PureSweep.keep g r := by
    apply Bool.eq_iff_iff.mpr
    simp [test,ok,List.all_eq_true,PureSweep.keep]
  have transported := layout.filter test
  unfold Relation PureSweep.sweep
  have useLeft : test ∘ (fun r : Clause Nat => (r.map (rename name)).toFinset) = PureSweep.keep f := funext left
  have useRight : test ∘ List.toFinset = PureSweep.keep g := funext right
  rw [List.filter_map,List.filter_map,useLeft,useRight] at transported
  exact transported

theorem prepare_relabel {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) : Relation name (PureSweep.prepare f) (PureSweep.prepare g) := by
  have steps (n : Nat) : Relation name ((PureSweep.sweep^[n]) f) ((PureSweep.sweep^[n]) g) := by
    induction n with
    | zero => exact layout
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact sweep_relabel inj ih
  have sameLength : f.length = g.length := by simpa only [List.length_map] using layout.length_eq
  unfold PureSweep.prepare
  rw [← sameLength]
  exact steps _

end CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.Layout

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL
open OccurrenceComponentCount (image normalize)
open TwoTerminal.SignedIncidence.PositiveWitness.Layout (Relation prepare_relabel)

set_option maxHeartbeats 1200000

private def parentLimit (f : CNF Nat) : Nat := ((rawQuotient f).vars.map (parent f)).toFinset.sup id

def extendedParent (f : CNF Nat) (v : Nat) : Nat :=
  if v ∈ (rawQuotient f).vars then parent f v else parentLimit f + 1 + v

theorem extended_parent_on_quotient {f : CNF Nat} {v : Nat} (live : v ∈ (rawQuotient f).vars) :
    extendedParent f v = parent f v :=
  ite_eq_left live

theorem extended_parent_injective {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) :
    Function.Injective (extendedParent f) := by
  have limit {v : Nat} (live : v ∈ (rawQuotient f).vars) : parent f v ≤ parentLimit f :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem live))
  intro x y equal
  by_cases hx : x ∈ (rawQuotient f).vars <;> by_cases hy : y ∈ (rawQuotient f).vars
  · exact quotient_parent_injective three hx hy (by simpa [extendedParent,hx,hy] using equal)
  · have below := limit hx
    simp only [extendedParent,ite_eq_left hx,ite_eq_right hy] at equal
    omega
  · have below := limit hy
    simp only [extendedParent,ite_eq_right hx,ite_eq_left hy] at equal
    omega
  · simp only [extendedParent,ite_eq_right hx,ite_eq_right hy] at equal
    omega

theorem quotient_counted_layout {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) :
    Relation (extendedParent f) (rawQuotient f) (sourceCore f) := by
  unfold Relation
  have decoded :
      (rawQuotient f).map
        (fun r => (r.map (TwoTerminal.SignedIncidence.PositiveWitness.Layout.rename (extendedParent f))).toFinset) =
      ((rawQuotient f).relabel (parent f)).map List.toFinset := by
    rw [CNF.relabel,List.map_map]
    apply List.map_congr_left
    intro r hr
    apply congrArg List.toFinset
    apply List.map_congr_left
    intro l hl
    exact Prod.ext (extended_parent_on_quotient (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)) rfl
  rw [decoded]
  exact recovered_rows_counted three

theorem refined_eq_prepared {f : CNF Nat} (shape : HornPair.LinearThree f) :
    SharedPhases.refineRows (table (image f)) = PureSweep.prepare (rawQuotient (normalize f)) := by
  change SharedPhases.narrow (PureSweep.prepare (rawQuotient (normalize f))) = _
  exact SharedPhases.narrow_fixed_if_ternary (fun r used =>
    let ⟨width,nodup⟩ := SharedPhases.DoublePhases.linear_quotient_shape shape r
      ((PureSweep.prepare_sublist _).subset used)
    ⟨width.ge,nodup⟩)

theorem refined_counted_layout {f : CNF Nat} (shape : HornPair.LinearThree f) :
    Relation (extendedParent (normalize f)) (SharedPhases.refineRows (table (image f))) (PureSweep.prepare f) := by
  have three : ∀ r ∈ normalize f,r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r used => (shape.1 r used).1.le)
  have transported := prepare_relabel (extended_parent_injective three) (quotient_counted_layout three)
  rw [SharedPhases.DoublePhases.linear_source_recovers shape] at transported
  rw [refined_eq_prepared shape]
  exact transported

theorem raw_refined_layout_of_both {f : CNF Nat} (shape : HornPair.LinearThree f) (both : PureSweep.BothSigns f) :
    SharedPhases.refineRows (table (image f)) = rawQuotient (normalize f) := by
  have three : ∀ r ∈ normalize f,r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r used => (shape.1 r used).1.le)
  have signs : PureSweep.BothSigns (sourceCore (normalize f)) :=
    (SharedPhases.DoublePhases.linear_source_recovers shape).symm ▸ both
  rw [refined_eq_prepared shape,PureSweep.prepare_of_both (quotient_both three signs)]

theorem refined_counted_layout_of_both {f : CNF Nat} (shape : HornPair.LinearThree f) (both : PureSweep.BothSigns f) :
    Relation (extendedParent (normalize f)) (SharedPhases.refineRows (table (image f))) f := by
  simpa only [PureSweep.prepare_of_both both] using refined_counted_layout shape

private def repeatedRow : Clause Nat := [(1,true),(2,true),(3,false)]

private def repeatedInput : CNF Nat := [repeatedRow,repeatedRow,[(1,false),(4,true),(5,true)]]

theorem repeated_source_owner_count : ∃ v ∈ (rawQuotient repeatedInput).vars,
    parent repeatedInput v = 1 ∧ AutarkyProfile.occurrences (rawQuotient repeatedInput) (v,true) = 2 := by
  have three : ∀ r ∈ repeatedInput,r.length = 3 := by
    have lengths : repeatedInput.all (fun r => decide (r.length = 3)) = true := by decide
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp lengths r hr)
  obtain ⟨q,hq,signs⟩ := quotient_of_source_row three (by decide : repeatedRow ∈ sourceCore repeatedInput)
  obtain ⟨v,hv,back⟩ := (matches_literal signs 1 true).mp (by decide)
  have live : v ∈ (rawQuotient repeatedInput).vars := CNF.mem_vars.mpr ⟨q,hq,true,hv⟩
  refine ⟨v,live,back,?_⟩
  have count := TwoTerminal.SignedIncidence.PositiveWitness.Layout.count_relabel
    (extended_parent_injective three) (quotient_counted_layout three) (v,true)
  change AutarkyProfile.occurrences (sourceCore repeatedInput) (extendedParent repeatedInput v,true) = _ at count
  rw [extended_parent_on_quotient live,back] at count
  exact count.symm.trans (by decide)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
