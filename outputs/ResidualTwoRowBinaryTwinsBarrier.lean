import ResidualTwoRowBinaryTwinsNative
import ResidualSignedIncidenceCoreHardness

namespace CanonicalResidual.Twin.BinaryConsequences

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build precedes path)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Entry (short)
open CanonicalResidual.TwoTerminal.SignedIncidence

set_option maxRecDepth 7900
set_option maxHeartbeats 850000

theorem learn_empty_of_distinct {f : CNF Nat} (shape : DistinctSupports.DistinctThree f) : learn f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  have derivation := learn_in_pair_front shape.1 used
  rw [fresh_empty_of_distinct shape] at derivation
  exact List.not_mem_nil derivation

theorem fold_fixed_of_distinct {f : CNF Nat} (shape : DistinctSupports.DistinctThree f) : foldRows f = f := by
  unfold foldRows
  rw [learn_empty_of_distinct shape]
  simp [retained]

private theorem empty_precedes (l t : Lit) : precedes (build ([] : CNF Nat)) l t = (l == t) := by
  have empty : build ([] : CNF Nat) = (false,[]) := rfl
  rw [empty]
  rcases l with ⟨v,b⟩
  rcases t with ⟨w,c⟩
  cases b <;> cases c <;> simp [precedes,path,PinSummary.ExteriorScope.GuardImplicationTable.read,Std.Sat.Literal.negate]

private theorem trim_empty (r : ClauseList) (nodup : r.Nodup) : BinaryClauseMinimum.trim (build []) r = r := by
  have isEligible : BinaryClauseMinimum.eligible (build []) r = r := by
    unfold BinaryClauseMinimum.eligible
    rw [List.dedup_eq_self.mpr nodup]
    apply List.filter_eq_self.mpr
    rintro ⟨v,b⟩ _
    rw [empty_precedes]
    cases b <;> simp [Std.Sat.Literal.negate]
  have stable : BinaryClauseMinimum.eraseStep (build []) r = r := by
    unfold BinaryClauseMinimum.eraseStep
    cases found : BinaryClauseMinimum.select (build [],r) with
    | none => rfl
    | some l =>
      obtain ⟨_,t,_,neq,edge⟩ := BinaryClauseMinimum.select_exact found
      rw [empty_precedes,beq_iff_eq] at edge
      exact (neq edge).elim
  unfold BinaryClauseMinimum.trim
  rw [isEligible,Function.iterate_fixed stable]

theorem minimum_fixed_of_pure {f : CNF Nat} (wide : ∀ r ∈ f, r.length = 3 ∧ (DistinctSupports.support r).card = 3) :
    BinaryClauseMinimum.close f = f := by
  have noCore : BinaryClauseMinimum.background f = [] := core_empty fun r hr => (wide r hr).1
  have step : BinaryClauseMinimum.pass f = f := by
    unfold BinaryClauseMinimum.pass
    rw [noCore]
    calc
      f.flatMap (BinaryClauseMinimum.emit (build [])) = f.flatMap (fun r => [r]) := by
        apply List.flatMap_congr
        intro r old
        obtain ⟨width,scope⟩ := wide r old
        have long : short r = false := by simp [short,width]
        have nodup := nodup_of_full_card ((row_card_of_support width scope).trans width.symm)
        obtain ⟨a,miss⟩ := miss_of_notTaut (ternary_notTaut width scope)
        have valid : BinaryClauseMinimum.Falsifiable [] r := (BinaryClauseMinimum.falsifiable_iff ..).mpr
          ⟨a,rfl,Bool.eq_false_iff.mpr fun yes => miss ((hit_toFinset _ _).mpr yes)⟩
        have retained : BinaryClauseMinimum.discard (build [],r) = false := Bool.eq_false_iff.mpr
          (fun dropped => ((BinaryClauseMinimum.discard_exact (by simp) r).mp dropped) valid)
        simp [BinaryClauseMinimum.emit,long,retained,trim_empty r nodup]
      _ = f := by simp
  exact Function.iterate_fixed step _

theorem linear_distinct {f : CNF Nat} (linear : HornPair.LinearThree f) : DistinctSupports.DistinctThree f := by
  refine ⟨linear.1,fun r hr s hs supportEq => ?_⟩
  by_contra distinct
  have small := linear.2 r hr s hs distinct
  rw [supportEq,inter_self,(linear.1 s hs).2] at small
  omega

def CommonFixed (f : CNF Nat) : Prop :=
  f.Nodup ∧ HornPair.LinearThree f ∧ ComponentCount.stabilize f = f ∧
    BinaryClauseMinimum.close f = f ∧ foldRows f = f ∧ SemanticSupport.PairLearning.fresh f = []

theorem from_incidence_core (f : Components.Core) : CommonFixed f.1 := by
  obtain ⟨linear,nodup,none⟩ := f.2
  have distinct := linear_distinct linear
  refine ⟨nodup,linear,?_,minimum_fixed_of_pure linear.1,fold_fixed_of_distinct distinct,fresh_empty_of_distinct distinct⟩
  rw [ComponentCount.stabilize_eq]
  exact Components.idle_rounds none _

def fixedSAT : Set (CNF Nat) := {f | CommonFixed f ∧ f.Satisfiable}

private theorem core_value_poly : ComputableInPolyTime Subtype.val Components.encCore encCNF := by
  obtain ⟨_,_,code⟩ := (id' (encIn := encCNF)).exists_degree
  exact (code.restrict _).computableInPolyTime

theorem common_fixed_hard : NPHard encCNF fixedSAT := by
  have reduction : PolyTimeReducible Components.encCore encCNF Components.coreSAT fixedSAT :=
    ⟨Subtype.val,core_value_poly,fun f => ⟨fun sat => ⟨from_incidence_core f,sat⟩,fun yes => yes.2⟩⟩
  exact Components.core_complete.2.trans reduction

theorem P_eq_NP_of_common_fixed_solver (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, CommonFixed f → (ask f = true ↔ f.Satisfiable)) {Input : Type} (encoding : Input ↪ List Bool) :
    P encoding = NP encoding :=
  Components.P_eq_NP_of_core_solver (fun f => ask f.1) (native.comp core_value_poly)
    (fun f => correct f.1 (from_incidence_core f)) encoding

end CanonicalResidual.Twin.BinaryConsequences
