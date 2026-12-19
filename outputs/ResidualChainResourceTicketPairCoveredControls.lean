import ResidualChainResourceTicketPairCoveredErase
import ResidualChainResourceTicketCoveredLinear
import ResidualPairCoveredEraseImage
import ResidualPairCoveredEraseLinearNames
import ResidualPairUniversalEraseImageReflect
import ResidualPairUniversalEraseLinear

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PairCovered.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open LiveDemand

set_option maxHeartbeats 840000
set_option maxRecDepth 8200

def source (cover : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],[(1,false),(3,true),(5,true)],
    [(2,cover),(4,true),(5,true)],[(2,false),(3,false),(6,true)],[(5,false),(6,false),(7,false)],
    [(4,false),(6,false),(8,false)],[(2,false),(7,true),(8,true)]]

theorem source_linear (cover : Bool) : HornPair.LinearThree (source cover) := by
  unfold HornPair.LinearThree
  cases cover <;> decide +kernel

private theorem source_both : PureSweep.BothSigns (source true) := by
  unfold PureSweep.BothSigns
  decide +kernel

private theorem source_nonhorn : ¬ Orientation.Renamable (source true) := by
  exact PairCoveredErase.both_signs_block_horn source_both (by decide +kernel)

private theorem source_sat : (source true).Satisfiable := ⟨fun v => v == 0 || v == 4,by decide +kernel⟩

theorem one_sign_sets_cover (b : Bool) : PairCoveredErase.safe (source b,(0,1)) = b := by
  cases b <;> decide +kernel

theorem local_projection_clause (b : Bool) (a : Nat → Bool) :
    (PairProjection.localProjection (source b,(0,1))).eval a = true ↔
      a 2 = true ∨ a 3 = true ∨ a 4 = true ∨ a 5 = true := by
  have ff : PairProjection.phase (source b,(0,1)) false false = [[(2,true)]] := by cases b <;> decide +kernel
  have ft : PairProjection.phase (source b,(0,1)) false true = [[(3,true),(5,true)]] := by cases b <;> decide +kernel
  have tf : PairProjection.phase (source b,(0,1)) true false = [[(3,true),(4,true)]] := by cases b <;> decide +kernel
  have tt : PairProjection.phase (source b,(0,1)) true true = [[(3,true),(4,true)],[(3,true),(5,true)]] := by cases b <;> decide +kernel
  rw [PairProjection.localProjection]
  simp only [PairProjection.disjoin_eval,ff,ft,tf,tt,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Bool.and_eq_true,Bool.or_eq_true,Literal.eval_eq_true_iff,and_true,or_false,Bool.false_eq_true]
  tauto

theorem flipped_exterior_is_obstruction : (PairProjection.outsideRows (source false,(0,1))).eval (fun _ => false) = true ∧
    (PairProjection.localProjection (source false,(0,1))).eval (fun _ => false) = false := by
  exact ⟨by decide +kernel,Bool.eq_false_of_not_eq_true (by simp [local_projection_clause])⟩

private def centerScan (f : CNF Nat) (u v : Nat) : Bool :=
  f.any fun c => [false,true].any fun a => [false,true].any fun b =>
    c.contains (u,a) && (c.contains (v,b) &&
      (f.all (fun r => r == c || (!(r.contains (u,a)) && !(r.contains (v,b)))) &&
        (f.filter (fun r => r.contains (u,!a))).all (fun r =>
          (f.filter (fun s => s.contains (v,!b))).all (fun s =>
            r.any (fun l => (l.1 != u) && ((l.1 != v) && s.contains l.negate))))))

private theorem center_scan_complete {f : CNF Nat} {u v : Nat}
    (h : PairUniversalErase.Linear.Centered f u v) : centerScan f u v = true := by
  obtain ⟨c,hc,a,b,atU,atV,isolated,opposes⟩ := h
  apply List.any_eq_true.mpr
  refine ⟨c,hc,List.any_eq_true.mpr ⟨a,by cases a <;> simp,List.any_eq_true.mpr ⟨b,by cases b <;> simp,?_⟩⟩⟩
  simp only [Bool.and_eq_true,List.contains_iff_mem]
  refine ⟨atU,atV,List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro r hr
    by_cases eq : r = c
    · simp [eq]
    · obtain ⟨left,right⟩ := isolated r hr eq
      simp [left,right]
  · intro r hr
    obtain ⟨used,negU⟩ := List.mem_filter.mp hr
    apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨seen,negV⟩ := List.mem_filter.mp hs
    obtain ⟨l,hl,offU,offV,other⟩ := opposes r used (List.contains_iff_mem.mp negU) s seen (List.contains_iff_mem.mp negV)
    exact List.any_eq_true.mpr ⟨l,hl,by simp [offU,offV,other]⟩

private theorem source_absolute_frozen : PairUniversalErase.pick (source true) = none := by
  have empty : (source true).distinctVars.all (fun u => (source true).distinctVars.all (fun v => !centerScan (source true) u v)) = true := by
    decide +kernel
  apply (PairUniversalErase.pick_none_iff _).mpr
  intro u hu v hv
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨apart,total⟩ := (PairUniversalErase.safe_iff _).mp yes
  have center := (PairUniversalErase.Linear.total_iff_centered (source_linear true) source_both hu hv apart).mp total
  have out := List.all_eq_true.mp (List.all_eq_true.mp empty u (CNF.mem_distinctVars.mpr hu)) v (CNF.mem_distinctVars.mpr hv)
  simp [center_scan_complete center] at out

attribute [local irreducible] PairUniversalErase.safe PairUniversalErase.pick CoveredPivot.Linear.image in
private theorem normalized_absolute_frozen {s : SignedPropagationSubstitution.Substitution Nat}
    (injective : CoveredPivot.Linear.LiveInjective s (source true)) :
    PairUniversalErase.pick (CoveredPivot.Linear.image s (source true)) = none := by
  apply (PairUniversalErase.pick_none_iff _).mpr
  intro x hx y hy
  obtain ⟨u,hu,eqU⟩ := PairUniversalErase.image_live_origin (s := s) (f := source true) hx
  obtain ⟨v,hv,eqV⟩ := PairUniversalErase.image_live_origin (s := s) (f := source true) hy
  subst x
  subst y
  apply Bool.eq_false_of_not_eq_true
  intro accepted
  have contradicts : PairUniversalErase.safe (source true,(u,v)) = true :=
    PairUniversalErase.image_safe_reflects injective hu hv accepted
  have refused := (PairUniversalErase.pick_none_iff (source true)).mp source_absolute_frozen u hu v hv
  exact Bool.false_ne_true (refused.symm.trans contradicts)

attribute [local irreducible] prepare Barrier.raw CoveredProjection.reduce PairErase.reduce PairUniversalErase.pick in
theorem actual_absolute_declines : PairErase.inspect 7 (Barrier.raw 7 (source true)) = none := by
  let f := source true
  have old := CoveredLinear.covered_recovers_exactly (cap := 7) (source_linear true) source_both
  obtain ⟨s,injective,imageEq⟩ := CoveredLinear.payload_image_witness 7 (CoveredPivot.Linear.exact_three (source_linear true))
  have stopped : PairUniversalErase.pick (CoveredPivot.Linear.image s f) = none := normalized_absolute_frozen injective
  have steady : PairUniversalErase.step (CoveredPivot.Linear.image s f) = CoveredPivot.Linear.image s f := by
    rw [PairUniversalErase.step,stopped]
    rfl
  have pairEq : PairErase.reduce (Barrier.raw 7 f) = AutarkyRecovery.payload 7 f := by
    rw [PairErase.reduce,old,imageEq]
    exact Function.iterate_fixed steady _
  have count : 7 < (AutarkyRecovery.payload 7 f).distinctVars.length := by
    rw [CoveredLinear.payload_count (source_linear true)]
    decide +kernel
  have fail := CoveredLinear.terminal_stalls (f := AutarkyRecovery.payload 7 f) (fun _ h => h) count
    (CoveredLinear.payload_nonhorn source_nonhorn)
  change PairErase.inspect 7 (Barrier.raw 7 f) = none
  rw [PairErase.inspect,pairEq,fail]
  rfl

attribute [local irreducible] prepare Barrier.raw CoveredProjection.reduce in
theorem actual_relative_support : (reduce (Barrier.raw 7 (source true))).distinctVars.length ≤ 7 := by
  let f := source true
  have shape := source_linear true
  have old := CoveredLinear.covered_recovers_exactly (cap := 7) shape source_both
  obtain ⟨s,injective,imageEq⟩ := CoveredLinear.payload_image_witness 7 (CoveredPivot.Linear.exact_three shape)
  have shape' := CoveredPivot.Linear.image_linear shape injective
  have both' := CoveredPivot.Linear.image_both (s := s) source_both
  have zero : 0 ∈ f.vars := by decide +kernel
  have one : 1 ∈ f.vars := by decide +kernel
  have enough := PairCoveredErase.closure_name_drop_linear shape' both'
    (PairUniversalErase.image_live (s := s) zero) (PairUniversalErase.image_live (s := s) one)
    (PairCoveredErase.safe_image injective (by decide) zero one (one_sign_sets_cover true))
  rw [reduce,old,imageEq]
  have count : (CoveredPivot.Linear.image s (source true)).distinctVars.length = 9 := by
    rw [CoveredPivot.Linear.image_name_count injective]
    decide +kernel
  omega

attribute [local irreducible] inspect prepare Barrier.raw checked Split.shapeCheck Split.encode Barrier.pad in
theorem actual_relative_accepts : inspect 7 (Barrier.raw 7 (source true)) = some true := by
  have shape := CoveredPivot.Linear.exact_three (source_linear true)
  have accepted : Split.shapeCheck (Barrier.raw 7 (source true)) = true := by
    rw [Barrier.raw]
    exact Split.encode_shape _ (Barrier.pad_width 7 shape)
  have ready := ((Split.shapeCheck_exact (Barrier.raw 7 (source true))).mp accepted).1
  have reached := inspect_small ready actual_relative_support
  cases h : inspect 7 (Barrier.raw 7 (source true)) with
  | none => simp [h] at reached
  | some b =>
    have yes := (inspect_exact h).mpr ((Barrier.raw_sat 7 _).mpr source_sat)
    simp [yes]

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PairCovered.Controls
