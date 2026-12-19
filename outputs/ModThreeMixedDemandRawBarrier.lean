import ModThreeMixedDemandRawImage
import ModThreePairMasksContractSingleton

/-! The older fallback branches receive no side clauses on this image.
Their common affine base survives singleton contraction unchanged. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (coordinates)
open Signatures (Trace trace)
open DemandFixedImage (label edges)
open PairMasks.Contract (AdmitsSingletons singletonWord)

set_option maxHeartbeats 4450000
set_option maxRecDepth 19000

theorem guardFrame_singletons (f : CNF Nat) : AdmitsSingletons (guardFrame f) := by
  constructor
  · rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hc
    simp [guardClause,Clause.eval_cons,Literal.eval]
  · intro x
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨⟨u,v⟩,edge,rfl⟩ := List.mem_map.mp hc
    have ne : label u ≠ label v := by
      intro same
      have eq := DemandFixedImage.label_injective same
      subst v
      exact DemandFixedImage.loopless f u edge
    have distinct : offset f + min (label u) (label v) ≠ offset f + max (label u) (label v) := by omega
    by_cases left : offset f + min (label u) (label v) = x
    · have right : offset f + max (label u) (label v) ≠ x := by omega
      simp [guardClause,Clause.eval_cons,Literal.eval,singletonWord,right]
    · simp [guardClause,Clause.eval_cons,Literal.eval,singletonWord,left]

theorem normal_has_wide {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nonempty : f ≠ []) :
    (normal f).all PairMasks.available = false := by
  apply Bool.eq_false_iff.mpr
  intro all
  have absent : ExclusiveRows.residual (normal f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [List.all_eq_true.mp all r hr]
  rw [normal_residual shape] at absent
  have count : (wide f).length = f.length := by
    simp [wide,demandReadings,DemandFixedImage.demands,ConflictTransversal.blocks]
  apply nonempty
  simpa [absent] using count.symm

theorem exclusive_choice_empty_passthrough (n : Nat) (ps : Trace)
    (wide : (coordinates n ps).all PairMasks.available = false) :
    ExclusiveChoice.verdict n ps [] = PairMasks.Contract.verdict n (coordinates n ps) := by
  let base := coordinates n ps
  have baseWide : base.all PairMasks.available = false := wide
  have rewriteEmpty : MixedMasks.AliasResolution.rewriteSide n base [] = [] := rfl
  have choice : ExclusiveChoice.firstPass n base [] = none := by
    simp only [ExclusiveChoice.firstPass,rewriteEmpty,PairHull.FeedbackPairs.close,List.length_nil,
      Function.iterate_zero,id_eq,ExclusiveChoice.finish,baseWide,Bool.false_eq_true,ite_false]
  have finish : Feedback.finish n base ([],[]) = PairMasks.Contract.verdict n base := by
    simp only [Feedback.finish,Feedback.emit,baseWide,List.map_nil,List.append_nil,Bool.and_false,
      Bool.false_eq_true,ite_false]
  have pairPass : PairHull.FeedbackPairs.firstPass n base [] = PairMasks.Contract.verdict n base := by
    simp only [PairHull.FeedbackPairs.firstPass,rewriteEmpty,PairHull.FeedbackPairs.close,List.length_nil,
      Function.iterate_zero,id_eq,finish]
  have feedbackPass : Feedback.firstPass n base [] = PairMasks.Contract.verdict n base := by
    simp only [Feedback.firstPass,Feedback.close,List.length_nil,Function.iterate_zero,id_eq,finish]
  have relativeForms : Relative.forms n base [] = base := List.append_nil _
  have splitForms : Split.forms n base [] = base := List.append_nil _
  simp only [ExclusiveChoice.verdict,PairHull.FeedbackPairs.verdict,MixedMasks.AliasResolution.verdict,
    Feedback.verdict,Relative.verdict,Split.verdict,show coordinates n ps = base from rfl,
    choice,pairPass,rewriteEmpty,feedbackPass,relativeForms,splitForms,List.map_nil,List.append_nil,Option.orElse_none]
  cases PairMasks.Contract.verdict n base <;> rfl

theorem raw_fallback_none {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nonempty : f ≠ []) :
    ExclusiveChoice.verdict (raw f).1.width (trace (raw f).1.width (raw f).1.rows) (raw f).2 = none := by
  let n := (raw f).1.width
  let ps := trace n (raw f).1.rows
  have same : coordinates n ps = normal f := by
    have form := normalized_raw f
    change coordinates n ps ++ [] = normal f at form
    simpa only [List.append_nil] using form
  have wide : (coordinates n ps).all PairMasks.available = false := by
    rw [same]
    exact normal_has_wide shape nonempty
  change ExclusiveChoice.verdict n ps [] = none
  rw [exclusive_choice_empty_passthrough n ps wide,same]
  have width : Width n (normal f) := by
    rw [← same]
    exact PairMasks.coordinate_width n (raw f).1.rows
  apply PairMasks.Contract.verdict_none_of_singletons width _ (normal_has_wide shape nonempty)
  rw [normal_core shape]
  exact guardFrame_singletons f

theorem reduceRaw_unresolved (f : CNF Nat) : DemandFunction.solve (reduceRaw f) = none := by
  rw [reduceRaw_exclusive_choice_dispatch]
  refine raw_fallback_none (DemandFixedImage.normalized_shape f) ?_
  intro empty
  have enough := DemandFixedImage.normalized_size f
  simp [empty] at enough

theorem no_totality_on_raw_image :
    ¬ ∀ f : CNF Nat,∃ b,DemandFunction.solve (reduceRaw f) = some b := by
  intro total
  obtain ⟨b,hit⟩ := total []
  rw [reduceRaw_unresolved] at hit
  contradiction

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage
