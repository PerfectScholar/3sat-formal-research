import ResidualConditionalHornGroupedAffineFixtureData
import AffineTriangularPivots

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 26000
set_option maxHeartbeats 7500000

private abbrev plan := Grouped.prepare raw
private abbrev facts := Grouped.close plan

theorem old_facts_inside_frame (k : Nat) : Grouped.after plan k ⊆ frame := by
  induction k with
  | zero =>
    intro r used
    have listed := List.contains_iff_mem.mp (List.mem_filter.mp used).2
    have seed : r ∈ seeds := by
      have eq : binary raw = seeds := by decide +kernel
      exact eq ▸ listed
    exact List.mem_append_left _ seed
  | succ k ih =>
    intro r used
    rw [Grouped.after_succ] at used
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp used).2 with old | new
    · exact ih (List.contains_iff_mem.mp old)
    · obtain ⟨g,marked,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp new)
      obtain ⟨listed,rejected⟩ := List.mem_filter.mp marked
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp each_uncovered_group_has_frame_model g listed)
        with inside | hasModel
      · exact List.contains_iff_mem.mp inside
      · exfalso
        obtain ⟨h,_seen,identity⟩ := List.mem_map.mp listed
        have witnessExists : (g.2 ++ frame).Satisfiable := ⟨_,hasModel⟩
        obtain ⟨a,frameModel⟩ := witnessExists
        rw [CNF.eval_append,Bool.and_eq_true] at frameModel
        have reduced : (g.2 ++ Grouped.after plan k).Satisfiable := by
          refine ⟨a,?_⟩
          rw [CNF.eval_append,Bool.and_eq_true]
          exact ⟨frameModel.1,(CNF.eval_eq_true_iff ..).mpr
            (fun r hr => (CNF.eval_eq_true_iff ..).mp frameModel.2 r (ih hr))⟩
        have width : ∀ q ∈ g.2 ++ Grouped.after plan k,q.length ≤ 2 := by
          intro r row
          rcases List.mem_append.mp row with hit | old
          · exact cofactor_width raw _ r (identity.symm ▸ hit)
          · exact Grouped.after_width raw k r old
        have sat := (TwoSAT.solve_eq_true_iff _).mpr ⟨width,reduced⟩
        simp [Grouped.rejects,sat] at rejected

private def pointA (v : Nat) : Bool := v == 8
private def pointB (v : Nat) : Bool := v == 18 || v == 17
private def pointC (v : Nat) : Bool := v == 18 || v == 17 || v == 8

private theorem frameA : frame.eval pointA = true := by decide +kernel
private theorem frameB : frame.eval pointB = true := by decide +kernel
private theorem frameC : frame.eval pointC = true := by decide +kernel

private theorem facts_model {a : Nat → Bool} (accepts : frame.eval a = true) : facts.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r used =>
    (CNF.eval_eq_true_iff ..).mp accepts r (old_facts_inside_frame _ used)

private theorem xor_points :
    (fun v => pointA v + (pointB v + pointC v)) = (fun _ => (false : Bool)) := by
  funext v
  by_cases i : v = 8
  · subst v
    rfl
  · have off : (v == 8) = false := by simp [i]
    simp [pointA,pointB,pointC,off,Bool.add_eq_xor]

private theorem zero_hull : (AffineFrameConsequences.hull facts).Holds (fun _ => false) := by
  let es := AffineFrameConsequences.hull facts
  have modelA := AffineFrameConsequences.hull_holds (Grouped.after_width raw _) (facts_model frameA)
  have modelB := AffineFrameConsequences.hull_holds (Grouped.after_width raw _) (facts_model frameB)
  have modelC := AffineFrameConsequences.hull_holds (Grouped.after_width raw _) (facts_model frameC)
  intro e used
  have affineA : ((e.vars.map pointA).sum : Bool) = e.rhs := modelA e used
  have affineB : ((e.vars.map pointB).sum : Bool) = e.rhs := modelB e used
  have affineC : ((e.vars.map pointC).sum : Bool) = e.rhs := modelC e used
  change ((e.vars.map (fun _ => false)).sum : Bool) = e.rhs
  rw [← xor_points,List.sum_map_add,List.sum_map_add,affineA,affineB,affineC]
  cases e.rhs <;> rfl

private theorem zero_extraction : (AffineCertificate.extract raw).Holds (fun _ => false) := by
  apply AffineTriangularPivots.zero_model
  have scan : (AffineCertificate.extract raw).all (fun eqn => !eqn.rhs) = true := by decide +kernel
  intro e seen
  have recorded := List.all_eq_true.mp scan e seen
  simpa only [Bool.not_eq_true'] using recorded

theorem global_affine_still_consistent : XORSAT.solve (joint ((assemble raw).1,(assemble raw).2.1)) = true :=
  (XORSAT.solve_eq_true_iff _).mpr ⟨fun _ => false,
    (AffineRelativeBasis.holds_append ..).mpr ⟨zero_extraction,zero_hull⟩⟩

private def uncaught : Row := [(0,true),(1,true),(7,false)]

theorem older_grouped_attempt_unresolved : Grouped.attempt raw = none := by
  have width : raw.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  have binarySat : TwoSAT.solve facts = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨Grouped.after_width raw _,⟨pointA,facts_model frameA⟩⟩
  have source : uncaught ∈ raw := by decide +kernel
  have noInFrame : frame.any (fun q => FusionClosure.subsumes q uncaught) = false := by decide +kernel
  have survives : uncaught ∈ FusionClosure.reduced raw facts := by
    have no : facts.any (fun q => FusionClosure.subsumes q uncaught) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro yes
      obtain ⟨q,seen,inside⟩ := List.any_eq_true.mp yes
      have should : frame.any (fun q => FusionClosure.subsumes q uncaught) = true :=
        List.any_eq_true.mpr ⟨q,old_facts_inside_frame _ seen,inside⟩
      exact Bool.false_ne_true (noInFrame.symm.trans should)
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨source,by simp [no]⟩)
  let reduced := FusionClosure.reduced raw facts
  have wide : reduced.all (fun r => decide (r.length ≤ 2)) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro all
    have small := List.all_eq_true.mp all uncaught survives
    exact (by decide : ¬ uncaught.length ≤ 2) (of_decide_eq_true small)
  have whenWide : TwoTerminal.finishBinary reduced = none := by
    change (if reduced.all (fun r => decide (r.length ≤ 2)) then some (TwoSAT.solve reduced) else none) = none
    simp [wide]
  unfold Grouped.attempt finish
  rw [ite_eq_left width,ite_eq_left binarySat]
  exact whenWide

#print axioms old_facts_inside_frame
#print axioms global_affine_still_consistent
#print axioms older_grouped_attempt_unresolved

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Controls
