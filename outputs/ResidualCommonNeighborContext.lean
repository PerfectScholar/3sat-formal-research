import ResidualCommonNeighborOddCycle
import ResidualBinaryClauseMinimumNative

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Entry
  (short)

set_option maxRecDepth 22500
set_option maxHeartbeats 14000000

theorem circulant_background_empty (n : Nat) : BinaryClauseMinimum.background (circulant n) = [] := by
  unfold BinaryClauseMinimum.background
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r entry
  obtain ⟨used,shortRow⟩ := List.mem_filter.mp entry
  obtain ⟨i,hi,b,rfl⟩ := root_triple used
  simp [short] at shortRow

private theorem uniform_row_shape {n : Nat} {t : Tag} (live : t.1 < n) :
    sourceRow n t = signed t.2 (span n t.1) := by
  obtain ⟨i,b⟩ := t
  simp [sourceRow,signed,span,offsets,Nat.mod_eq_of_lt live]

private theorem empty_context_trim {n : Nat} (wide : 14 ≤ n) {t : Tag} (live : t.1 < n) :
    BinaryClauseMinimum.trim (build []) (sourceRow n t) = sourceRow n t := by
  let r := sourceRow n t
  let s := BinaryClauseMinimum.trim (build []) r
  have uniform : ∀ l ∈ r,l.2 = t.2 := by
    intro l member
    rw [show r = _ from uniform_row_shape live] at member
    exact (mem_signed.mp (l.eta ▸ member)).2
  have sub : s.Sublist r := BinaryClauseMinimum.trim_sublist _ _
  have back : r ⊆ s := by
    intro l inR
    let a (v : Nat) := if v = l.1 then t.2 else !t.2
    have win : r.eval a = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨l,inR,by simp [a,uniform l inR]⟩
    have lifted := (BinaryClauseMinimum.trim_relative (f := []) (by simp) r a (by simp [CNF.eval_nil])).mpr win
    obtain ⟨k,inS,sign⟩ := (Clause.eval_eq_true_iff ..).mp lifted
    have ksign := uniform k (sub.subset inS)
    have same : k.1 = l.1 := by
      by_contra neq
      simp [a,neq,ksign] at sign
    have eq : k = l := Prod.ext same (ksign.trans (uniform l inR).symm)
    exact eq ▸ inS
  have clean : r.Nodup := by
    rw [show r = _ from uniform_row_shape live]
    exact (span_nodup (by omega : 3 < n)).map_on (fun _ _ _ _ eq => congrArg Prod.fst eq)
  exact sub.eq_of_length_le (clean.length_le_of_subset back)

private theorem empty_context_keeps {n : Nat} {t : Tag} (live : t.1 < n) :
    BinaryClauseMinimum.discard (build [],sourceRow n t) = false := by
  let a (_ : Nat) := !t.2
  have off : (sourceRow n t).eval a = false := by
    obtain ⟨i,b⟩ := t
    cases b <;> simp [sourceRow,a,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  rw [Bool.eq_false_iff]
  intro discard
  apply (BinaryClauseMinimum.discard_exact (f := []) (by simp) (sourceRow n t)).mp discard
  exact (BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨a,by simp [CNF.eval_nil],off⟩

theorem circulant_context_fixed {n : Nat} (wide : 14 ≤ n) :
    BinaryClauseMinimum.close (circulant n) = circulant n := by
  have fixed : BinaryClauseMinimum.pass (circulant n) = circulant n := by
    have each (r : Clause Nat) (used : r ∈ circulant n) :
        BinaryClauseMinimum.emit (build []) r = [r] := by
      obtain ⟨i,hi,b,rfl⟩ := root_triple used
      change BinaryClauseMinimum.emit (build []) (sourceRow n (i,b)) = [sourceRow n (i,b)]
      have narrow : short (sourceRow n (i,b)) = false := by simp [short,sourceRow]
      simp [BinaryClauseMinimum.emit,narrow,empty_context_keeps (t := (i,b)) hi,
        empty_context_trim (t := (i,b)) wide hi]
    unfold BinaryClauseMinimum.pass
    rw [circulant_background_empty]
    calc
      _ = (circulant n).flatMap (fun r => [r]) := List.flatMap_congr (fun _ used => each _ used)
      _ = circulant n := by simp
  exact Function.iterate_fixed fixed _

def contextProbe (f : Formula) : Option Bool := probe (BinaryClauseMinimum.close f)

theorem contextProbe_sound {f : Formula} {b : Bool} (found : contextProbe f = some b) :
    b = true ∧ f.Satisfiable := by
  obtain ⟨truth,sat⟩ := probe_sound found
  exact ⟨truth,(BinaryClauseMinimum.close_sat f).mp sat⟩

theorem contextProbe_poly : ComputableInPolyTime contextProbe encCNF (encOption encBool) :=
  probe_poly.comp BinaryClauseMinimum.close_poly

theorem context_odd_still_undecided {n : Nat} (wide : 14 ≤ n) (odd : n%2 = 1) :
    contextProbe (circulant n) = none := by
  simp [contextProbe,circulant_context_fixed wide,odd_cycle_probe_none wide odd]

def contextSolve (tailCap : Nat) (f : Formula) : Option Bool :=
  (contextProbe f).orElse (fun _ => solve tailCap f)

theorem contextSolve_exact {tailCap : Nat} {f : Formula} {b : Bool}
    (found : contextSolve tailCap f = some b) : b = true ↔ f.Satisfiable := by
  cases initial : contextProbe f with
  | none => exact solve_exact (by simpa [contextSolve,initial] using found)
  | some v =>
    have answer : v = b := by simpa [contextSolve,initial] using found
    obtain ⟨truth,sat⟩ := contextProbe_sound initial
    exact ⟨fun _ => sat,fun _ => answer.symm.trans truth⟩

theorem contextSolve_poly (tailCap : Nat) : ComputableInPolyTime (contextSolve tailCap) encCNF (encOption encBool) :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly contextProbe_poly (solve_poly tailCap)

theorem contextSolve_preserves {tailCap : Nat} {f : Formula} {b : Bool}
    (old : solve tailCap f = some b) : contextSolve tailCap f = some b := by
  cases found : contextProbe f with
  | none => simpa [contextSolve,found] using old
  | some a =>
    obtain ⟨truth,sat⟩ := contextProbe_sound found
    have oldTruth := (solve_exact old).mpr sat
    simp [contextSolve,found,truth,oldTruth]

def contextDecision (tailCap : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (contextSolve tailCap f).getD false

theorem context_P_eq_NP_of_total_ternary {tailCap : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f,row.length ≤ 3) → ∃ answer,contextSolve tailCap f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (contextDecision tailCap) encCNF encBool :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (contextSolve_poly tailCap) (const false))
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨contextDecision tailCap,time,fun f => ?_⟩
  change ((∀ row ∈ f,row.length ≤ 3) ∧ f.Satisfiable) ↔ contextDecision tailCap f = true
  by_cases valid : ∀ row ∈ f,row.length ≤ 3
  · obtain ⟨b,found⟩ := total f valid
    rw [and_iff_right valid]
    simpa [contextDecision,(FiveBoundary.widthCheck_exact f).mpr valid,found] using (contextSolve_exact found).symm
  · have bad : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [contextDecision,valid,bad]

private def pinned : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],
   [(0,false)],[(1,false)],[(2,true)],[(3,true)]]

theorem context_recovers_pinned :
    probe pinned = none ∧ contextProbe pinned = some true ∧ pinned.Satisfiable := by
  have found : contextProbe pinned = some true := by decide +kernel
  exact ⟨by decide +kernel,found,(contextProbe_sound found).2⟩

private def coupled : Formula :=
  [[(0,false)],[(1,false),(3,false)],[(0,true),(1,true),(2,true)],[(0,true),(3,true),(2,true)]]

theorem context_recovers_coupled :
    TwoSAT.solve ([(0,true),(1,true)] :: BinaryClauseMinimum.background coupled) = true ∧
    TwoSAT.solve ([(0,true),(3,true)] :: BinaryClauseMinimum.background coupled) = true ∧
    probe coupled = none ∧ contextProbe coupled = some true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms circulant_context_fixed
#print axioms contextProbe_sound
#print axioms contextProbe_poly
#print axioms context_odd_still_undecided
#print axioms contextSolve_exact
#print axioms contextSolve_poly
#print axioms contextSolve_preserves
#print axioms context_P_eq_NP_of_total_ternary
#print axioms context_recovers_pinned
#print axioms context_recovers_coupled

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
