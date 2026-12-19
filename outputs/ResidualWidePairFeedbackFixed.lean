import ResidualWidePairFeedbackPadding

/-! No capacity query can settle a candidate denial on the padded
triangle-free images. Consequently neither binary feedback catalogue
adds a clause, and singleton contraction also halts at its input. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open ImplicationCover (base)
open TwoClauseConsequences (wideRows denial candidates_exact)
open TwoWideBinaryClosure.Cached (Lit)
open PooledUnits.TriangleFree.Padding (Shape)
open MatchingFrame (linearlyPlaced_of_linear singleton_declines_iff)
open MatchingFrame.StallPadding (obstruction_of_wedge)
open UnitDenial (sourceUnit_iff unitPrep_single)
open CachedDenials (key keys viable)

set_option maxHeartbeats 2300000

private theorem support_width {f : CNF Nat} (linear : HornPair.LinearThree f)
    {ps : Clause Nat} {r : Clause Nat} (used : r ∈ f.restrictList ps) : r.length ≤ 3 := by
  have size := LinearTwoPinMinimum.support_length_of_residual linear used
  exact size ▸ LinearTwoPinMinimum.residual_at_most_three linear used

theorem pad_direct_declines {f : CNF Nat} (shape : Shape f) : inspect (pad f) = none := by
  have pure := (linearlyPlaced_of_linear (pad_shape shape).1).pure
  apply (Bare.inspect_declines_iff_opposite_wedge pure).mpr
  simpa only [CNF.restrictList_nil,Bare.wide_eq_self pure] using
    (wedge_survives f (ps := []) (by decide))

theorem pad_singleton_declines {f : CNF Nat} (shape : Shape f) (v : Nat) (b : Bool) :
    inspect ((pad f).restrict v b) = none := by
  apply (singleton_declines_iff (linearlyPlaced_of_linear (pad_shape shape).1) v b).mpr
  apply obstruction_of_wedge
  exact wedge_survives f (ps := [(v,b)]) (by simp)

private theorem residual_empty {f : CNF Nat} (pure : Bare.Pure f) :
    ConditionalCapacity.residual f [] = f := by
  have no : sourceUnits f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l used
    have seen := pure.width _ (sourceUnit_iff.mp used)
    simp at seen
  simp [ConditionalCapacity.residual,denial,unitPrep,no]

private theorem residual_single {f : CNF Nat} (pure : Bare.Pure f) (l : Lit) :
    ConditionalCapacity.residual f [l] = f.restrict l.1 (!l.2) := by
  simp [ConditionalCapacity.residual,denial,Std.Sat.Literal.negate,unitPrep,Bare.cofactor_unit_free pure]

theorem pad_two_distinct_declines {f : CNF Nat} (shape : Shape f) {l r : Lit}
    (apart : l.1 ≠ r.1) : inspect (ConditionalCapacity.residual (pad f) [l,r]) = none := by
  classical
  let f' := pad f
  let raw := f'.restrictList (denial [l,r])
  have ⟨linear,triangle⟩ := pad_shape shape
  have layout : PooledUnits.QuietFrame.Layout raw :=
    PooledUnits.TriangleFree.cofactor_layout linear triangle l.1 r.1 apart (!l.2) (!r.2)
  by_cases empty : sourceUnits raw = []
  · have eq : ConditionalCapacity.residual f' [l,r] = raw := by
      change raw.restrictList (sourceUnits raw) = raw
      rw [empty,CNF.restrictList_nil]
    rw [eq]
    exact inspect_declines_of_opposite_wedge layout (no_units_of_empty_sourceUnits empty)
      (fun _ used => support_width linear used) (wedge_survives f (ps := denial [l,r]) (by simp [denial]))
  · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ empty
    let pins := denial [l,r] ++ [w]
    have eq : ConditionalCapacity.residual f' [l,r] = f'.restrictList pins := by
      change unitPrep raw = _
      rw [unitPrep_single layout hw]
      simp [pins,raw,CNF.restrictList,List.foldl_append]
    have ⟨frame,menus⟩ := UnitDenial.prepared_residual_shape linear triangle apart hw
    apply (MatchingFrame.inspect_declines_iff frame menus).mpr
    apply obstruction_of_wedge
    rw [eq]
    exact wedge_survives f (ps := pins) (by simp [pins,denial])

theorem pad_all_denials_decline {f : CNF Nat} (shape : Shape f) {q : Clause Nat} (width : q.length ≤ 2) :
    inspect (ConditionalCapacity.residual (pad f) q) = none := by
  have pure := (linearlyPlaced_of_linear (pad_shape shape).1).pure
  rcases q with _ | ⟨l,_ | ⟨r,_ | ⟨u,tail⟩⟩⟩
  · rw [residual_empty pure]
    exact pad_direct_declines shape
  · rw [residual_single pure]
    exact pad_singleton_declines shape _ _
  · by_cases same : l.1 = r.1
    · have eq : ConditionalCapacity.residual (pad f) [l,r] = ConditionalCapacity.residual (pad f) [l] := by
        have keep := congrArg unitPrep (CachedDenials.restrict_key (pad f) [l,r])
        simpa only [key,ite_eq_left same,ConditionalCapacity.residual] using keep.symm
      rw [eq,residual_single pure]
      exact pad_singleton_declines shape _ _
    · exact pad_two_distinct_declines shape same
  · simp at width

theorem pad_singleton_fixed {f : CNF Nat} (shape : Shape f) :
    IndexedProbing.Closure.finish (pad f) = (true,none,pad f) := by
  rw [IndexedProbing.Closure.finish_stalls_iff,IndexedProbing.Closure.round_stalls_iff]
  refine ⟨pad_direct_declines shape,fun l _ => ?_⟩
  rw [Bare.singleton_inspection_eq_cofactor (linearlyPlaced_of_linear (pad_shape shape).1).pure]
  exact pad_singleton_declines shape _ _

private theorem key_properties {q : Clause Nat} (width : q.length ≤ 2) :
    (key q).length ≤ 2 ∧ (denial (key q)).Pairwise (fun l r => l.1 ≠ r.1) := by
  rcases q with _ | ⟨l,_ | ⟨r,_ | ⟨u,more⟩⟩⟩
  · simp [key,denial]
  · simp [key,denial]
  · by_cases same : l.1 = r.1
    · simp [key,same,denial]
    · by_cases order : l.1 < r.1
      · simp [key,same,order,denial,Std.Sat.Literal.negate]
      · simp [key,same,order,denial,Std.Sat.Literal.negate,Ne.symm same]
  · simp at width

private theorem key_width {f : CNF Nat} {q : Clause Nat} (used : q ∈ keys f) : q.length ≤ 2 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact (key_properties (candidates_exact.mp hp).1).1

theorem pad_feedback_step_fixed {f : CNF Nat} (shape : Shape f) :
    ConditionalCapacity.Feedback.step (ConditionalCapacity.Feedback.prepare (pad f)) [] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q used
  obtain ⟨listed,old | ⟨_,reject⟩⟩ := ConditionalCapacity.Feedback.step_exact.mp used
  · exact List.not_mem_nil old
  · have no := pad_all_denials_decline shape (key_width listed)
    simp [ConditionalCapacity.Feedback.augmented,ConditionalCapacity.Feedback.prepare,
      ConditionalCapacity.refutes,no] at reject

theorem pad_feedback_fixed {f : CNF Nat} (shape : Shape f) :
    ConditionalCapacity.Feedback.close (ConditionalCapacity.Feedback.prepare (pad f)) = [] := by
  rw [ConditionalCapacity.Feedback.close_eq,ConditionalCapacity.Feedback.atRound,
    Function.iterate_fixed (pad_feedback_step_fixed shape)]

theorem pad_closedFormula {f : CNF Nat} (shape : Shape f) :
    ConditionalCapacity.Feedback.closedFormula (pad f) = pad f := by
  rw [ConditionalCapacity.Feedback.closedFormula,pad_feedback_fixed shape]
  simp [ConditionalCapacity.Feedback.prepare,ConditionalCapacity.Feedback.augmented]

theorem pad_conditional_learned_empty {f : CNF Nat} (shape : Shape f) :
    ConditionalCapacity.learned (pad f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q learned
  obtain ⟨listed,bad | bad⟩ := ConditionalCapacity.learned_exact.mp learned
  have properties := key_properties (candidates_exact.mp listed).1
  have stays := pad_all_denials_decline shape properties.1
  · have refuted := ConditionalCapacity.refutes_retains (CachedDenials.base_shortcut properties.2 bad)
    change ConditionalCapacity.refutes (ConditionalCapacity.residual (pad f) (key q)) = true at refuted
    simp [ConditionalCapacity.refutes,stays] at refuted
  · have stays := pad_all_denials_decline shape (key_properties (candidates_exact.mp listed).1).1
    simp [ConditionalCapacity.refutes,stays] at bad

theorem pad_conditional_enrich {f : CNF Nat} (shape : Shape f) :
    ConditionalCapacity.enrich (pad f) = pad f := by
  simp [ConditionalCapacity.enrich,pad_conditional_learned_empty shape]

theorem pad_wide_learned_empty {f : CNF Nat} (shape : Shape f) :
    WidePairSupport.learned (pad f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q used
  have ⟨listed,found⟩ := List.mem_filter.mp used
  have quiet := pad_all_denials_decline shape (candidates_exact.mp listed).1
  have wrong : inspect (ConditionalCapacity.residual (pad f) q) = some false :=
    Capacity.inspect_rejects found
  rw [quiet] at wrong
  contradiction

theorem pad_cached_enrich {f : CNF Nat} (shape : Shape f) : CachedDenials.enrich (pad f) = pad f := by
  simp [CachedDenials.enrich_eq,WidePairSupport.enrich,pad_wide_learned_empty shape]

theorem pad_later_eq_cached {f : CNF Nat} (shape : Shape f) (k cap : Nat) :
    IndexedProbing.later k cap (pad f) = TwoWideBinaryClosure.Cached.decideCNF k cap (pad f) := by
  let answer := TwoWideBinaryClosure.Cached.decideCNF k cap (pad f)
  have forward : ConditionalCapacity.afterLearn k cap (pad f) = answer := by
    simp [ConditionalCapacity.afterLearn,pad_direct_declines shape,answer]
  have sameFallback : CachedDenials.afterInspect k cap (pad f) = answer := by
    rw [CachedDenials.afterInspect,pad_cached_enrich shape]
    change answer.orElse (fun _ => answer) = answer
    cases answer <;> rfl
  unfold IndexedProbing.later ConditionalCapacity.Feedback.tryClosed ConditionalCapacity.Feedback.older
  rw [pad_closedFormula shape,pad_conditional_enrich shape,sameFallback,forward]
  change answer.orElse (fun _ => answer.orElse fun _ => answer) = answer
  cases answer <;> rfl

theorem pad_portfolio_eq_cached {f : CNF Nat} (shape : Shape f) (k cap : Nat) :
    IndexedProbing.Closure.decideCNF k cap (pad f) = TwoWideBinaryClosure.Cached.decideCNF k cap (pad f) := by
  have geometry := linearlyPlaced_of_linear (pad_shape shape).1
  have shapeTrue := (MatchingFrame.geometryCheck_exact _).mpr geometry
  have halt := (MatchingFrame.stallsAtInput_exact geometry).mpr (pad_singleton_fixed shape)
  have guard : (MatchingFrame.geometryCheck (pad f) && MatchingFrame.stallsAtInput (pad f)) = true :=
    Bool.and_eq_true_iff.mpr ⟨shapeTrue,halt⟩
  rw [← MatchingFrame.decideCNF_agrees,MatchingFrame.decideCNF,ite_eq_left guard]
  exact pad_later_eq_cached shape k cap

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

