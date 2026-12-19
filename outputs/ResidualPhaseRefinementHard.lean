import ResidualPhaseRefinementNative
import ResidualTwoTerminalHardNative

/-! The single phase chosen by a model can still encode the entire source instance. -/
namespace CanonicalResidual.PhaseRefinement

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParallelProjection (Presentation encPresentation)
open PhaseEnvelopes (Task tasks core samePhase Binary encTask block)

private def pinnedRegion (f : CNF Nat) : TwoTerminal.Region :=
  (TwoTerminalHardPhase.terminals,TwoTerminalHardPhase.interior f)

def pinned (f : CNF Nat) : Presentation := (TwoTerminalHardPhase.forceZero f,[pinnedRegion f])

private theorem pinned_local (f : CNF Nat) :
    TwoTerminal.localRows (pinned f).1 (pinnedRegion f).2 = TwoTerminalHardPhase.build f := by
  have valid := TwoTerminalHardPhase.allowed_interior f
  change TwoTerminal.localRows (TwoTerminalHardPhase.forceZero f) (TwoTerminalHardPhase.interior f) = _
  unfold TwoTerminal.localRows TwoTerminalHardPhase.forceZero
  simp only [List.filter_cons,TwoTerminal.touches,List.any_cons,List.any_nil,Bool.or_false,
    List.contains_iff_mem]
  have left : 0 ∉ TwoTerminalHardPhase.interior f := valid.2.1
  have right : 1 ∉ TwoTerminalHardPhase.interior f := valid.2.2.1
  simpa [left,right,TwoTerminal.localRows] using TwoTerminalHardPhase.localRows_full f

set_option maxHeartbeats 800000 in
theorem pinned_core (f : CNF Nat) : core (pinned f) = [[(0,false)],[(1,false)]] := by
  have valid := TwoTerminalHardPhase.allowed_interior f
  have left : 0 ∉ TwoTerminalHardPhase.interior f := valid.2.1
  have right : 1 ∉ TwoTerminalHardPhase.interior f := valid.2.2.1
  have noOutside : TwoTerminal.outsideRows (TwoTerminalHardPhase.build f) (TwoTerminalHardPhase.interior f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r listed
    obtain ⟨original,off⟩ := TwoTerminal.mem_outside.mp listed
    have local_ : r ∈ TwoTerminal.localRows (TwoTerminalHardPhase.build f) (TwoTerminalHardPhase.interior f) := by
      rw [TwoTerminalHardPhase.localRows_full]
      exact original
    obtain ⟨_,l,present,inside⟩ := TwoTerminal.mem_local.mp local_
    exact off l present inside
  have interiors : ParallelProjection.interiors (pinned f).2 = TwoTerminalHardPhase.interior f := by
    simp [pinned,ParallelProjection.interiors,pinnedRegion]
  rw [core,interiors]
  change (([(0,false)] :: [(1,false)] :: TwoTerminalHardPhase.build f).filter
    (fun r => !TwoTerminal.touches (TwoTerminalHardPhase.interior f) r)) = _
  simp only [List.filter_cons]
  rw [show (TwoTerminal.touches (TwoTerminalHardPhase.interior f) [(0,false)]) = false by
      simp [TwoTerminal.touches,left],show (TwoTerminal.touches (TwoTerminalHardPhase.interior f) [(1,false)]) = false by
      simp [TwoTerminal.touches,right]]
  change [(0,false)] :: [(1,false)] :: TwoTerminal.outsideRows (TwoTerminalHardPhase.build f)
    (TwoTerminalHardPhase.interior f) = _
  rw [noOutside]

theorem pinned_layout (f : CNF Nat) : ParallelProjection.openLayout (pinned f) = true := by
  apply (ParallelProjection.openLayout_iff _).mpr
  have valid := TwoTerminalHardPhase.allowed_interior f
  have local_ := pinned_local f
  refine ⟨?_,?_,?_⟩
  · intro q listed
    have same : q = pinnedRegion f := by simpa [pinned] using listed
    subst q
    refine ⟨valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.1,?_,?_,?_⟩
    · intro v hv
      have used := valid.2.2.2.2.1 hv
      obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
      exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr),b,lit⟩)
    · simp [pinned,ParallelProjection.interiors]
    · intro r hr l hl
      have original : r ∈ TwoTerminal.localRows (TwoTerminalHardPhase.build f) (TwoTerminalHardPhase.interior f) := by
        rw [TwoTerminalHardPhase.localRows_full]
        exact local_ ▸ hr
      exact valid.2.2.2.2.2.2 r original l hl
  · intro q hq r hr different
    have eq : q = r := (List.mem_singleton.mp hq).trans (List.mem_singleton.mp hr).symm
    exact (different eq).elim
  · intro q hq
    have eq : q = pinnedRegion f := List.mem_singleton.mp hq
    subst q
    simpa [pinned,ParallelProjection.interiors,pinnedRegion] using And.intro valid.2.1 valid.2.2.1

private theorem run_keeps_core (p : Presentation) : core p ⊆ (PhaseEnvelopes.run p).1 := by
  have extend (ts : List Task) (s : PhaseEnvelopes.State) :
      s.1 ⊆ (ts.foldl (PhaseEnvelopes.advance p.1) s).1 := by
    induction ts generalizing s with
    | nil => exact fun _ h => h
    | cons t rest ih =>
      intro row old
      apply ih (PhaseEnvelopes.advance p.1 s t)
      by_cases meets : PhaseEnvelopes.compatible s t = true
      · cases answer : PhaseEnvelopes.localAnswer p.1 t with
        | none => simpa [PhaseEnvelopes.advance,meets,answer] using old
        | some b =>
          cases b
          · simpa only [PhaseEnvelopes.advance,meets,ite_true,answer] using (List.mem_cons_of_mem (block t) old)
          · simpa [PhaseEnvelopes.advance,meets,answer] using old
      · simpa [PhaseEnvelopes.advance,meets] using old
  exact extend (tasks p) (core p,[])

private theorem prepare_keeps_scope (p : Presentation) : (prepare p).2 ⊆ tasks p := by
  unfold prepare
  exact List.filter_sublist.subset

private theorem prepare_keeps_core (p : Presentation) : core p ⊆ (prepare p).1 := run_keeps_core p

private theorem pins_select_zero {s : State} {t : Task} (picked : next s = .inr t)
    (border : t.1.1 = (0,1)) (left : [(0,false)] ∈ s.1) (right : [(1,false)] ∈ s.1) :
    t.2 = (false,false) := by
  obtain ⟨upper,phase⟩ := next_query_model picked
  have x := CNF.eval_eq_of_mem_singleton left upper
  have y := CNF.eval_eq_of_mem_singleton right upper
  unfold samePhase at phase
  rw [border] at phase
  change (TwoSAT.assignment s.1 0,TwoSAT.assignment s.1 1) = t.2 at phase
  rw [x,y] at phase
  exact phase.symm

theorem selected_pinned_phase {f : CNF Nat} {t : Task} (picked : next (prepare (pinned f)) = .inr t) :
    t = (pinnedRegion f,(false,false)) := by
  have list : t ∈ tasks (pinned f) := @prepare_keeps_scope (pinned f) t (@next_queries_pending (prepare (pinned f)) t picked)
  have singleton : t.1 ∈ [pinnedRegion f] := (@PhaseEnvelopes.task_mem (pinned f) t).mp list
  have region := List.mem_singleton.mp singleton
  have border : t.1.1 = (0,1) := congrArg Prod.fst region
  have leftCore : [(0,false)] ∈ core (pinned f) := by rw [pinned_core]; simp
  have rightCore : [(1,false)] ∈ core (pinned f) := by rw [pinned_core]; simp
  have phase := @pins_select_zero (prepare (pinned f)) t picked border
    (@prepare_keeps_core (pinned f) [(0,false)] leftCore)
    (@prepare_keeps_core (pinned f) [(1,false)] rightCore)
  exact Prod.ext region phase

theorem pinned_query_sat {f : CNF Nat} {t : Task} (picked : next (prepare (pinned f)) = .inr t) :
    (localQuery (pinned f) t).Satisfiable ↔ f.Satisfiable := by
  rw [selected_pinned_phase picked]
  change (((TwoTerminal.localRows (pinned f).1 (pinnedRegion f).2).restrict 0 false).restrict 1 false).Satisfiable ↔ _
  rw [pinned_local]
  have exactPhase := TwoTerminalHardPhase.specification_sat f false false
  simpa [TwoTerminal.specification,TwoTerminalHardPhase.terminals,TwoTerminalHardPhase.localRows_full] using exactPhase

theorem pinned_poly : ComputableInPolyTime pinned encCNF encPresentation := by
  have formula := cons' (const ([(0,false)] : Clause Nat))
    (cons' (const ([(1,false)] : Clause Nat)) TwoTerminalHardPhase.build_poly)
  have region := (const TwoTerminalHardPhase.terminals (encOut := encPair encNat encNat)).prod
    TwoTerminalHardPhase.interior_poly
  exact formula.prod (cons' region (const []))

private def answerPinnedModel (ask : CNF Nat → Bool) (p : Presentation) : Bool :=
  (next (prepare p)).elim id (fun t => ask (localQuery p t))

private theorem answerPinnedModel_poly {ask : CNF Nat → Bool} (native : ComputableInPolyTime ask encCNF encBool) :
    ComputableInPolyTime (answerPinnedModel ask) encPresentation encBool := by
  exact sumElimWithInput (next_poly.comp prepare_poly) (snd encPresentation encBool)
    (native.comp localQuery_poly)

private theorem answerPinnedModel_correct (ask : CNF Nat → Bool) (f : CNF Nat)
    (correct : ∀ t, next (prepare (pinned f)) = .inr t →
      (ask (localQuery (pinned f) t) = true ↔ (localQuery (pinned f) t).Satisfiable)) :
    answerPinnedModel ask (pinned f) = true ↔ f.Satisfiable := by
  cases picked : next (prepare (pinned f)) with
  | inl b =>
    have valid := (ParallelProjection.openLayout_iff (pinned f)).mp (pinned_layout f)
    have width : Binary (core (pinned f)) := by simp [pinned_core,Binary]
    have done : b = true ↔ (pinned f).1.Satisfiable := next_answer_sound valid (prepare_invariant valid width) picked
    have sat : (pinned f).1.Satisfiable ↔ f.Satisfiable := TwoTerminalHardPhase.forceZero_sat f
    simpa only [answerPinnedModel,picked,Sum.elim_inl,id_eq] using done.trans sat
  | inr t =>
    simpa only [answerPinnedModel,picked,Sum.elim_inr] using (correct t picked).trans (pinned_query_sat picked)

theorem P_eq_NP_of_answering_selected (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f : CNF Nat, (∀ r ∈ f, r.length ≤ 3) → ∀ t,
      next (prepare (pinned f)) = .inr t →
      (ask (localQuery (pinned f) t) = true ↔ (localQuery (pinned f) t).Satisfiable)) :
    ∀ {Input : Type} (enc : Input ↪ List Bool), P enc = NP enc := by
  have normalize := pinned_poly.comp SupportBlindReduction.reduceThreeSAT_poly
  have encoded := (answerPinnedModel_poly native).comp normalize
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider _ encoded
  intro f
  have width : ∀ r ∈ SupportBlindReduction.reduceThreeSAT f, r.length ≤ 3 := by
    intro r hr
    exact ((SupportBlindReduction.reduceThreeSAT_shape f).1 r hr).1.le
  have answer := answerPinnedModel_correct ask (SupportBlindReduction.reduceThreeSAT f)
    (correct (SupportBlindReduction.reduceThreeSAT f) width)
  simpa only [Function.comp_apply] using answer.trans (TwoTerminalHardPhase.normalized_sat f)

end CanonicalResidual.PhaseRefinement

#print axioms CanonicalResidual.PhaseRefinement.selected_pinned_phase
#print axioms CanonicalResidual.PhaseRefinement.P_eq_NP_of_answering_selected
