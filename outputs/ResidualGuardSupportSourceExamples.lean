import ResidualGuardSupportSourceNative
import ResidualGuardSupportFoldingExamples
import SupportBlindNative

namespace CanonicalResidual.GuardSupport.SourceProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open DistinctSupports (DistinctThree support support_mono card_pair)

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def ternaryReject : CNF Nat :=
  [[(0,true),(1,true),(2,false)],[(0,true),(1,false)],[(0,false),(1,true)],
   [(0,false),(1,false)],[(2,true),(0,true)]]

def ternaryAccept : CNF Nat :=
  [[(0,false),(1,true),(3,false)],[(0,false),(2,true)],[(1,false),(0,true)],
   [(1,false),(2,true)],[(2,false),(0,true)],[(2,false),(1,true)],[(3,true),(0,false)]]

theorem fourSigns_rejected : probeThree Packing.fourSigns = some false := by
  rw [probeThree,Folding.fourSigns_still_open]
  decide +kernel

theorem fourSigns_binary_rejected : TwoTerminal.finishBinary Packing.fourSigns = some false := by
  decide +kernel

theorem ternaryReject_needs_projection :
    Folding.probeThree ternaryReject = none ∧ TwoTerminal.finishBinary ternaryReject = none := by
  decide +kernel

theorem ternaryAccept_needs_projection :
    Folding.probeThree ternaryAccept = none ∧ TwoTerminal.finishBinary ternaryAccept = none := by
  decide +kernel

theorem ternaryReject_projected : (binaryCore ternaryReject).all (fun r => decide (r.length ≤ 2)) = true := by
  decide +kernel

theorem ternaryAccept_projected : (binaryCore ternaryAccept).all (fun r => decide (r.length ≤ 2)) = true := by
  decide +kernel

theorem ternaryReject_decided : probeThree ternaryReject = some false := by
  rw [probeThree,ternaryReject_needs_projection.1]
  decide +kernel

theorem ternaryAccept_decided : probeThree ternaryAccept = some true := by
  rw [probeThree,ternaryAccept_needs_projection.1]
  decide +kernel

theorem distinct_no_projection {f : CNF Nat} (shape : DistinctThree f) : choose f = none := by
  cases h : choose f with
  | none => rfl
  | some p =>
    obtain ⟨r,used,gate⟩ := (choose_safe h).gate
    have allowed := (Folding.pairRow_exact.mp gate).2.2
    have sub : r ⊆ [p.1,p.2] := by
      intro l hl
      simpa using allowed l hl
    have size := (Finset.card_le_card (support_mono sub)).trans
      (show (support [p.1,p.2]).card ≤ 2 by simpa [support] using card_pair p.1.1 p.2.1)
    have impossible : (support r).card = 3 := (shape.1 r used).2
    omega

theorem distinct_fixed {f : CNF Nat} (shape : DistinctThree f) : close f = f := by
  have one : step f = f := by simp [step,distinct_no_projection shape]
  rw [close,Function.iterate_fixed one]

private theorem name_inj {r : Clause Nat} (h : (r.map Prod.fst).Nodup) {l m : Signal}
    (left : l ∈ r) (right : m ∈ r) (same : l.1 = m.1) : l = m := by
  induction r with
  | nil => simp at left
  | cons x rest ih =>
    have both := List.nodup_cons.mp h
    rcases List.mem_cons.mp left with rfl | inL <;> rcases List.mem_cons.mp right with rfl | inR
    · rfl
    · exact (both.1 (List.mem_map.mpr ⟨m,inR,same.symm⟩)).elim
    · exact (both.1 (List.mem_map.mpr ⟨l,inL,same⟩)).elim
    · exact ih both.2 inL inR

theorem distinct_tidy {f : CNF Nat} (shape : DistinctThree f) : tidy f = f := by
  have unique (r : Clause Nat) (used : r ∈ f) : (r.map Prod.fst).Nodup := by
    have e : ((r.map Prod.fst).dedup).length = (r.map Prod.fst).length := by
      rw [← List.card_toFinset,List.length_map]
      exact (shape.1 r used).2.trans (shape.1 r used).1.symm
    exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length e)
  have noTaut (r : Clause Nat) (used : r ∈ f) : !SignedPropagationSubstitution.tautology r = true := by
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨l,inside,twin⟩ := List.any_eq_true.mp yes
    have both : flip l ∈ r := List.contains_iff_mem.mp twin
    have same := name_inj (unique r used) inside both rfl
    have signs := congrArg Prod.snd same
    cases bit : l.2 <;> simp [flip,bit] at signs
  have filter_eq : (f.filter (fun r => !SignedPropagationSubstitution.tautology r)) = f :=
    List.filter_eq_self.mpr noTaut
  rw [tidy,filter_eq,HornPair.clean]
  conv_rhs => rw [← List.map_id f]
  exact List.map_congr_left (fun r hr => List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (unique r hr)))

theorem distinct_attempt_unknown {f : CNF Nat} (shape : DistinctThree f) (hasRow : f ≠ []) : attempt f = none := by
  have width : f.all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true ((shape.1 r hr).1.le))
  have no : f.all (fun r => decide (r.length ≤ 2)) = false := by
    apply Bool.eq_false_iff.mpr
    intro narrow
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil f hasRow
    have h := of_decide_eq_true (List.all_eq_true.mp narrow r used)
    have n := (shape.1 r used).1
    omega
  rw [attempt,ite_eq_left width,binaryCore,distinct_fixed shape,distinct_tidy shape]
  change (if f.all (fun r => decide (r.length ≤ 2)) then _ else none) = none
  simp [no]

def eightSigns : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

theorem eightSigns_unsatisfiable : eightSigns ∉ ThreeSAT := by
  rintro ⟨_,a,ok⟩
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [eightSigns,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z] at ok

theorem eightSigns_still_open : probeThree eightSigns = none := by
  decide +kernel

def FixedThree : Set (CNF Nat) := {f | close f = f ∧ f ∈ ThreeSAT}

theorem fixedThree_hard : NPHard encCNF FixedThree := by
  apply ThreeSAT_npHard.trans ⟨SupportBlindReduction.reduceThreeSAT,SupportBlindReduction.reduceThreeSAT_poly,?_⟩
  intro f
  let g := SupportBlindReduction.reduceThreeSAT f
  have shape : DistinctThree g := SupportBlindReduction.reduceThreeSAT_shape f
  have width : ∀ r ∈ g, r.length ≤ 3 := fun r hr => (shape.1 r hr).1.le
  change f ∈ ThreeSAT ↔ close g = g ∧ (∀ r ∈ g, r.length ≤ 3) ∧ g.Satisfiable
  rw [and_iff_right (distinct_fixed shape),and_iff_right width]
  exact (SupportBlindReduction.reduceThreeSAT_correct f).trans (and_iff_right shape)

end CanonicalResidual.GuardSupport.SourceProjection

#print axioms CanonicalResidual.GuardSupport.SourceProjection.ternaryReject_decided
#print axioms CanonicalResidual.GuardSupport.SourceProjection.ternaryAccept_decided
#print axioms CanonicalResidual.GuardSupport.SourceProjection.distinct_attempt_unknown
#print axioms CanonicalResidual.GuardSupport.SourceProjection.eightSigns_still_open
#print axioms CanonicalResidual.GuardSupport.SourceProjection.fixedThree_hard
