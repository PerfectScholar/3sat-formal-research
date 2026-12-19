import ResidualAffineObservationRankPrivateDirectionNative
import ResidualAffineObservationRankAbsorptionCertificate

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable deny deny_exact)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

private theorem falsifies_body {q : Query} {a : Assignment} {c : Clause Nat}
    (hc : c ∈ q.2) (failed : c.eval a = false) : q.2.eval a = false := by
  cases h : q.2.eval a with
  | false => rfl
  | true => exact (Bool.false_ne_true (failed.symm.trans ((CNF.eval_eq_true_iff ..).mp h c hc))).elim

private theorem witness_from_closed {q : Query} {c : Clause Nat} (hc : c ∈ (RankOneClosure.close q).2) :
    ∃ a : Assignment, (RankOneClosure.close q).1.Holds a ∧ c.eval a = false := by
  obtain ⟨a,ha⟩ := (RankOneClosure.close_residual_rank q hc).1
  obtain ⟨bad,base⟩ := (holds_append ..).mp ha
  exact ⟨a,base,(deny_exact c a).mp bad⟩

private theorem stack_zero_none {q : Query} (sat : Satisfiable q)
    {a : Assignment} (ha : q.1.Holds a) (failed : q.2.eval a = false) :
    Stack.execute 0 0 q = none := by
  rw [Stack.execute_eq]
  exact (zero_caps_terminal sat ha failed).2.2

theorem absorbed_zero_stalls {q : Query} (sat : Satisfiable q) (nonempty : (RankOneClosure.close q).2 ≠ []) :
    Absorbed.solve 0 0 q = none := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨a,ha,failed⟩ := witness_from_closed hc
  have first := stack_zero_none ((Absorbed.closed_sat q).mpr sat) ha (falsifies_body hc failed)
  have orig := (RankOneClosure.iterate_scope q q.2.length).2.1.subset hc
  have fallback := stack_zero_none sat (RankOneClosure.iterate_board q _ _ ha) (falsifies_body orig failed)
  have nonzero : (RankOneClosure.close q).2.isEmpty = false := by simpa using nonempty
  simp [Absorbed.solve,Absorbed.finish,nonzero,first,fallback]

/-- On positive queries the all-zero caps cover exactly the queries cleared
    by the two preprocessing operations, including the fallback route. -/
theorem zero_caps_iff_cleared {q : Query} (sat : Satisfiable q) :
    solve 0 0 q = some true ↔ (prepare q).2 = [] := by
  by_cases empty : (prepare q).2 = []
  · have live : XORSAT.Satisfiable (prepare q).1 := by
      obtain ⟨a,ha,_⟩ := (prepare_exact q).mpr sat
      exact ⟨a,ha⟩
    simp [empty,solve_of_cleared empty,(XORSAT.solve_eq_true_iff _).mpr live]
  · obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ empty
    have closed : c ∈ (RankOneClosure.close q).2 :=
      (iterate_sublist (RankOneClosure.close q) _).subset hc
    obtain ⟨a,ha,failed⟩ := witness_from_closed closed
    have board : (prepare q).1.Holds a := by
      unfold prepare
      rw [show (close (RankOneClosure.close q)).1 = (RankOneClosure.close q).1 from
        iterate_board (RankOneClosure.close q) _]
      exact ha
    have first := stack_zero_none ((prepare_exact q).mpr sat) board (falsifies_body hc failed)
    have old := absorbed_zero_stalls sat (fun nil => by simp [nil] at closed)
    have nonzero : (prepare q).2.isEmpty = false := by simpa using empty
    simp [solve,Absorbed.finish,nonzero,first,old,empty]

theorem clear_of_one_distinct {q : Query} (sat : Satisfiable q) {c : Clause Nat}
    (only : ∀ r ∈ (RankOneClosure.close q).2, r = c) : (prepare q).2 = [] := by
  let t := RankOneClosure.close q
  by_cases empty : t.2 = []
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    have orig := (iterate_sublist t _).subset hr
    simp [empty] at orig
  · obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ empty
    have hc : c ∈ t.2 := only r hr ▸ hr
    have absent : without t.2 c = [] := List.eq_nil_iff_forall_not_mem.mpr fun d hd =>
      (mem_without.mp hd).2 (only d (mem_without.mp hd).1)
    obtain ⟨a,ha,failed⟩ := witness_from_closed hc
    obtain ⟨b,hb,yes⟩ := (Absorbed.closed_sat q).mpr sat
    obtain ⟨l,hl,hread⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes c hc)
    have differs : a l.1 ≠ b l.1 := by
      intro agree
      have aYes : c.eval a = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,agree.trans hread⟩
      rw [failed] at aYes
      contradiction
    have hit : removable t c = true := (removable_exact (q := t) ⟨a,ha⟩ c).mpr
      ⟨a,b,ha,hb,by intro v hv; rw [absent] at hv; exact (List.not_mem_nil hv).elim,l.1,
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩),differs⟩
    have singleRound : (step t).2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun d hd => by
      obtain ⟨before,tested⟩ := mem_step.mp hd
      cases only d before
      rw [hit] at tested
      contradiction
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    cases length : t.2.length with
    | zero => exact empty (List.length_eq_zero_iff.mp length)
    | succ n =>
      change d ∈ (step^[t.2.length] t).2 at hd
      rw [length,Function.iterate_succ_apply] at hd
      have still := (iterate_sublist (step t) n).subset hd
      simp [singleRound] at still

/-- A partial trace can certify a small upper bound on the retained body
    without executing saturation on the full input. -/
theorem residual_subset_of_trace {q : Query} {trace : List Job} {remaining : CNF Nat}
    (valid : validate q [] trace = true)
    (covers : ∀ c ∈ q.2, c ∈ remaining ∨ c ∈ trace.map Job.clause) :
    (RankOneClosure.close q).2 ⊆ remaining := by
  intro c hc
  have orig := (RankOneClosure.iterate_scope q q.2.length).2.1.subset hc
  rcases covers c orig with keep | removed
  · exact keep
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp removed
    have trueOn := validate_sound (known := []) (fun _ _ _ bad => (List.not_mem_nil bad).elim)
      valid j hj
    obtain ⟨a,ha,failed⟩ := witness_from_closed hc
    exact (Bool.false_ne_true (failed.symm.trans (trueOn a ha))).elim

def traceBoard (q : Query) (trace : List Job) : Equations := q.1 ++ trace.map Job.learned

private theorem trace_realized {q : Query} {trace : List Job} {known : Equations} {a : Assignment}
    (valid : validate q known trace = true) (base : q.1.Holds a) (earlier : known.Holds a)
    (pins : AffineSystem.Holds (trace.map Job.learned) a) :
    ∀ j ∈ trace, j.clause.eval a = true := by
  induction trace generalizing known with
  | nil => simp
  | cons j rest ih =>
    obtain ⟨allowed,remaining⟩ := Bool.and_eq_true_iff.mp valid
    have scope : j.localBoard ⊆ q.1 ++ known := by
      intro e he
      exact List.contains_iff_mem.mp (List.all_eq_true.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).2 e he)
    have report : RankOneClosure.inspect (j.localBoard,j.clause) = some j.learned :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp allowed).2
    have holding : j.localBoard.Holds a :=
      fun e he => (holds_append ..).mpr ⟨base,earlier⟩ e (scope he)
    have taken : j.learned.Holds a := pins _ List.mem_cons_self
    intro k hk
    rcases List.mem_cons.mp hk with rfl | later
    · exact (RankOneClosure.inspect_exact report holding).mp taken
    · exact ih remaining (fun e he => by
        rcases List.mem_cons.mp he with rfl | gone
        · exact taken
        · exact earlier e gone)
        (fun e he => pins e (List.mem_cons_of_mem _ he)) k later

theorem residual_retains_of_trace {q : Query} {trace : List Job} {remaining : CNF Nat}
    (valid : validate q [] trace = true)
    (covers : ∀ c ∈ q.2, c ∈ remaining ∨ c ∈ trace.map Job.clause)
    (openRows : ∀ c ∈ remaining, ¬ RankOneClosure.Local (traceBoard q trace) c)
    {c : Clause Nat} (original : c ∈ q.2) (retained : c ∈ remaining) :
    c ∈ (RankOneClosure.close q).2 := by
  classical
  have stable : RankOneClosure.Stable q (traceBoard q trace) := by
    constructor
    · exact fun a ha => ((holds_append ..).mp ha).1
    · intro r hr law a ha
      rcases covers r hr with still | covered
      · exact (openRows r still law).elim
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp covered
        obtain ⟨base,pins⟩ := (holds_append ..).mp ha
        exact trace_realized valid base (fun _ he => (List.not_mem_nil he).elim) pins _ hj
  by_contra missing
  have implication : ∀ a : Assignment, (traceBoard q trace).Holds a → c.eval a = true :=
    fun a ha => RankOneClosure.iterate_removed q _ original missing
      (RankOneClosure.stable_entails_close stable a ha)
  exact openRows c retained ⟨⟨[],false⟩,fun a ha =>
    by simp [AffineEquation.Holds,Bool.zero_eq_false,implication a ha]⟩

theorem Stable.of_entails {F G : Equations} {f : CNF Nat} (stable : Stable F f)
    (live : XORSAT.Satisfiable G) (entails : RankOneClosure.Entails G F) : Stable G f := by
  have base : XORSAT.Satisfiable F := by
    obtain ⟨a,ha⟩ := live
    exact ⟨a,entails a ha⟩
  intro c hc
  cases h : removable (G,f) c with
  | false => rfl
  | true =>
    obtain ⟨a,b,ha,hb,same,v,hv,diff⟩ := (removable_exact (q := (G,f)) live c).mp h
    have hit := (removable_exact (q := (F,f)) base c).mpr
      ⟨a,b,entails a ha,entails b hb,same,v,hv,diff⟩
    exact (Bool.false_ne_true ((stable c hc).symm.trans hit)).elim

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection

