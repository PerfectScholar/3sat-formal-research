import ResidualScopeGuardWitnessPropagationPrivateSplitJointGroups
import ResidualScopeGuardImplicationTableNative
import ResidualSemanticSupportPinnedChoices

/-! Query one binary reachability table for every partial assignment. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardImplicationTable (Oracle build precedes precedes_exact precedes_poly encOracle)
open GuardAnchorChain (Fits)

set_option maxHeartbeats 1250000

def pinOK (p : Oracle × Clause Nat) : Bool :=
  !p.1.1 && p.2.all fun l => p.2.all fun r => !(precedes p.1 l r.negate)

theorem pinOK_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (pins : Clause Nat) :
    pinOK (build f,pins) = true ↔ ∃ a, f.eval a = true ∧ Fits pins a := by
  classical
  simp only [pinOK,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
  constructor
  · rintro ⟨notDead,checks⟩
    have sat : f.Satisfiable := by
      by_contra no
      exact Bool.false_ne_true (notDead.symm.trans ((GuardImplicationTable.conflict_exact width).mpr no))
    have pairs (l r : Literal Nat) (hl : l ∈ pins) (hr : r ∈ pins) :
        ∃ a : Nat → Bool, f.eval a = true ∧ BoundaryStates.Fits a [l,r] := by
      have no : ¬ GuardAnchorOrder.Precedes f l r.negate := fun h =>
        Bool.false_ne_true ((checks l hl r hr).symm.trans ((precedes_exact width l r.negate).mpr h))
      unfold GuardAnchorOrder.Precedes at no
      push Not at no
      obtain ⟨a,model,left,right⟩ := no
      have fitL := (Literal.eval_eq_true_iff a l).mp left
      have fitR : a r.1 = r.2 := by
        obtain ⟨v,s⟩ := r
        cases s <;> cases bit : a v <;> simp_all [Literal.eval,Std.Sat.Literal.negate]
      exact ⟨a,model,by simp [BoundaryStates.Fits,fitL,fitR]⟩
    have one (l : Literal Nat) (hl : l ∈ pins) : ∃ a : Nat → Bool, f.eval a = true ∧ BoundaryStates.Fits a [l] := by
      obtain ⟨a,model,fit⟩ := pairs l l hl hl
      exact ⟨a,model,fun r hr => fit r (List.mem_cons_of_mem _ hr)⟩
    have compatible : pins.Pairwise (fun l r => ∃ a : Nat → Bool, f.eval a = true ∧ BoundaryStates.Fits a [l,r]) :=
      List.pairwise_iff_getElem.mpr fun _ _ hi hj _ => pairs _ _ (List.getElem_mem hi) (List.getElem_mem hj)
    obtain ⟨b,model,fit⟩ := SemanticSupport.PinnedChoices.extend_selected (pins := []) width
      (by obtain ⟨a,h⟩ := sat; exact ⟨a,h,by simp [BoundaryStates.Fits]⟩) one compatible
    exact ⟨b,model,fun l used => (Literal.eval_eq_true_iff b l).mpr (fit l (by simpa using used))⟩
  · rintro ⟨a,model,fit⟩
    have sat : f.Satisfiable := ⟨a,model⟩
    refine ⟨Bool.eq_false_iff.mpr (fun h => ((GuardImplicationTable.conflict_exact width).mp h) sat),?_⟩
    intro l hl r hr
    apply Bool.eq_false_iff.mpr
    intro implied
    have off := (precedes_exact width l r.negate).mp implied a model (fit l hl)
    have on := (Literal.eval_eq_true_iff a r).mp (fit r hr)
    obtain ⟨v,s⟩ := r
    cases s <;> simp [Literal.eval,Std.Sat.Literal.negate,on] at off

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encPair encOracle R

theorem pinOK_poly : ComputableInPolyTime pinOK P encBool := by
  let H := encPair P L
  let X := encPair H L
  let parent := fst H L
  let outer := parent.snd'
  let neg := ((fst encNat encBool).prod (bool_not.comp (snd encNat encBool))).comp (snd H L)
  have impl := precedes_poly.comp (parent.fst'.fst'.prod (outer.prod neg))
  have inner := allWithInput (test := fun (p : (Oracle × Clause Nat) × Literal Nat) (r : Literal Nat) =>
    !(precedes p.1.1 p.2 r.negate)) (fst P L).snd' (bool_not.comp impl)
  have scan := allWithInput (test := fun (p : Oracle × Clause Nat) l => p.2.all fun r => !(precedes p.1 l r.negate))
    (snd encOracle R) inner
  exact bool_and' (bool_not.comp (fst encOracle R).fst') scan

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups
