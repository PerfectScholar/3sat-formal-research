import ResidualScopeGuardWitnessPropagationPrivateSplitJointGroupsNative
import ResidualScopeGuardWitnessPropagationPrivateSplitJointSixExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups.Examples

open Cslib.Logic.PL
open NAE (ThreeUniform LargeUnions)
open GuardAnchorChain (Fits)
open DistinctSupports (support)

set_option maxHeartbeats 1500000

theorem seven_resolved : Groups.solve 1 (Six.Examples.sevenSource,Six.Examples.sevenPins) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have shape := Six.Examples.seven_shape
  have exactCheck := solve_exact (k := 1) shape.1 shape.2.1 shape.2.2.1 shape.2.2.2.1 shape.2.2.2.2.le
    Six.Examples.sevenPins (by decide +kernel)
  exact Six.Examples.seven_indirect_unit_missed.2 (exactCheck.mp yes)

def center (i : Fin 3) : Clause Nat :=
  if i.val = 0 then [(10,true),(12,true),(13,true)] else
  if i.val = 1 then [(10,false),(11,false),(14,false)] else [(11,true),(15,true),(16,true)]

def centers : CNF Nat := [center 0,center 1,center 2]

def tenSource : CNF Nat := centers ++
  [[(0,false),(1,false),(12,false)],[(2,false),(3,false),(13,false)],[(4,true),(5,true),(14,true)],
   [(6,false),(7,false),(15,false)],[(8,false),(9,false),(16,false)]]

def tenPins : Clause Nat :=
  [(0,true),(1,true),(2,true),(3,true),(4,false),(5,false),(6,true),(7,true),(8,true),(9,true)]

def tenModel (skipped : Fin 3) (v : Nat) : Bool :=
  ([0,1,2,3,6,7,8,9,14] : List Nat).contains v || (v == 10 && skipped.val != 0) || (v == 11 && skipped.val != 2)

def without (skipped : Fin 3) : CNF Nat := tenSource.filter fun r => r != center skipped

theorem ten_shape : DistinctThree tenSource ∧ Covers tenSource (patch tenSource) ∧
    ThreeUniform (patch tenSource) ∧ LargeUnions (patch tenSource) 8 ∧ (patch tenSource).card = 8 := by
  refine ⟨by unfold DistinctThree; decide +kernel,by unfold Covers; decide +kernel,
    by unfold ThreeUniform; decide +kernel,?_,by decide +kernel⟩
  have checked : ∀ t ∈ (patch tenSource).powerset, t.Nonempty → t.card ≤ 8 →
      2*t.card+1 ≤ (t.biUnion id).card := by decide +kernel
  exact fun t subset => checked t (Finset.mem_powerset.mpr subset)

theorem ten_choice_models : ∀ skipped : Fin 3,
    (Six.frame (tenSource,tenPins)).eval (tenModel skipped) = true ∧ (without skipped).eval (tenModel skipped) = true := by
  decide +kernel

theorem ten_no_extension : ¬ ∃ a, Fits tenPins a ∧ tenSource.eval a = true := by
  rintro ⟨a,fit,model⟩
  have bit (l : Literal Nat) (used : l ∈ tenPins) : a l.1 = l.2 := (Literal.eval_eq_true_iff ..).mp (fit l used)
  have b0 : a 0 = true := bit (0,true) (by decide +kernel)
  have b1 : a 1 = true := bit (1,true) (by decide +kernel)
  have b2 : a 2 = true := bit (2,true) (by decide +kernel)
  have b3 : a 3 = true := bit (3,true) (by decide +kernel)
  have b4 : a 4 = false := bit (4,false) (by decide +kernel)
  have b5 : a 5 = false := bit (5,false) (by decide +kernel)
  have b6 : a 6 = true := bit (6,true) (by decide +kernel)
  have b7 : a 7 = true := bit (7,true) (by decide +kernel)
  have b8 : a 8 = true := bit (8,true) (by decide +kernel)
  have b9 : a 9 = true := bit (9,true) (by decide +kernel)
  have constraints : (a 10 = true ∨ a 12 = true ∨ a 13 = true) ∧ (a 10 = false ∨ a 11 = false ∨ a 14 = false) ∧
      (a 11 = true ∨ a 15 = true ∨ a 16 = true) ∧ a 12 = false ∧ a 13 = false ∧ a 14 = true ∧ a 15 = false ∧ a 16 = false := by
    simpa [tenSource,centers,center,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
      b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,or_assoc,and_assoc] using model
  obtain ⟨first,middle,last,f0,f1,f2,f3,f4⟩ := constraints
  have x : a 10 = true := by simpa [f0,f1] using first
  have y : a 11 = true := by simpa [f3,f4] using last
  simp [x,y,f2] at middle

theorem ten_two_groups_miss : Groups.solve 2 (tenSource,tenPins) = true := by
  apply List.all_eq_true.mpr
  intro g listed
  obtain ⟨sub,size⟩ := offer_shape listed
  have short := Short.conditioned_width (w := 2) (by decide) (tenSource,tenPins)
  apply (test_exact short (fun r hr => (ten_shape.1 r (sub hr)).1.le) size).mpr
  have three : (patch centers).card = 3 := by decide +kernel
  have few := (patch_count g).trans size
  obtain ⟨e,he,off⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (patch g).card < (patch centers).card by omega)
  obtain ⟨r,hr,rfl⟩ := mem_patch.mp he
  have placement : ∃ i : Fin 3, center i = r := by
    simp only [centers,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨i,rfl⟩ := placement
  refine ⟨tenModel i,(ten_choice_models i).1,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro q used
  rw [gather_exact] at used
  obtain ⟨original,tag⟩ := rowsOn_mem.mp used
  have diff : q ≠ center i := fun eq => off (eq ▸ tag)
  have survives : q ∈ without i := List.mem_filter.mpr ⟨original,bne_iff_ne.mpr diff⟩
  exact (CNF.eval_eq_true_iff ..).mp (ten_choice_models i).2 q survives

theorem ten_three_groups_detect : Groups.solve 3 (tenSource,tenPins) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have shape := ten_shape
  have exactCheck := solve_exact (k := 3) shape.1 shape.2.1 shape.2.2.1 shape.2.2.2.1 shape.2.2.2.2.le
    tenPins (by decide +kernel)
  exact ten_no_extension (exactCheck.mp yes)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups.Examples
