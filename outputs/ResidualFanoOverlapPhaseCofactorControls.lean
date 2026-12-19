import ResidualFanoOverlapPhaseCofactorNative
import ResidualFanoOverlapPhaseFeedbackControls

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open Projection (packet)

set_option maxHeartbeats 3100000
set_option maxRecDepth 8000

private abbrev sites := Feedback.Controls.chainSites
private def plain : Base := (Feedback.Controls.barePins,locate sites)
private def loop : Base :=
  (plain.1 ++ [[(21,true),(1,true)],[(1,false),(11,false)],[(11,true),(21,false)]],plain.2)

private def makePlan (q : Base) : Plan := plan (frame q,q.2)
private def loopPlan := makePlan loop
private def plainPlan := makePlan plain
private def negativeQuery : Query := (loopPlan,(1,false))
private def assumption (ones : List Nat) (v : Nat) : Bool := ones.contains v

private theorem read_unit {f : CNF Nat} {l : Literal Nat} {a : Nat → Bool}
    (inside : [l] ∈ f) (model : f.eval a = true) : a l.1 = l.2 := by
  have h := (CNF.eval_eq_true_iff ..).mp model _ inside
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false] at h
  exact (Literal.eval_eq_true_iff ..).mp h

private theorem read_pair {f : CNF Nat} {u v : Nat} {b c : Bool} {a : Nat → Bool}
    (inside : [(u,b),(v,c)] ∈ f) (model : f.eval a = true) (absent : a u = !b) : a v = c := by
  have h := (CNF.eval_eq_true_iff ..).mp model _ inside
  cases b <;> simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,absent] using h

private theorem outside_to_basis {q : Base} {r : Clause Nat} {ms : Clause Nat}
    (row : r ∈ q.1) (width : r.length ≤ 2) : r ∈ basis (makePlan q) ms := by
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_filter.mpr ⟨List.mem_append_left _ row,decide_eq_true width⟩

private theorem old_in_trial {p : Plan} {l : Literal Nat} {r : Clause Nat}
    (row : r ∈ p.1.1) : r ∈ tested (p,l) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ row))

private theorem seed_in_trial (p : Plan) (l : Literal Nat) : [l] ∈ tested (p,l) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))

private theorem gate_in_trial {q : Query} {l : Literal Nat} {r : Clause Nat}
    (on : l ∈ close (plant q)) (gate : (l,r) ∈ q.1.2) : r ∈ tested q :=
  List.mem_append_right _ (active_mem.mpr ⟨l,on,gate⟩)

private def low := assumption [7,11,12,13,21,22,23]
private def high := assumption [1,2,3,7]

theorem loop_baseline_empty : Feedback.close loopPlan = [] := by
  have quiet : step loopPlan [] = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l found
    obtain ⟨key,flag⟩ := List.mem_filter.mp found
    change unitForced (GuardImplicationTable.build (basis loopPlan []),l) = true at flag
    have implied := (unitForced_exact (basis_binary (plan_binary _) []) l).mp flag
    have compatible : ∀ m ∈ loopPlan.1.2, low m.1 ≠ m.2 ∨ high m.1 ≠ m.2 := by decide +kernel
    rcases compatible l key with fails | fails
    · exact fails (implied low (by decide +kernel))
    · exact fails (implied high (by decide +kernel))
  have stationary : ∀ n,(step loopPlan)^[n] [] = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply,quiet,ih]
  exact stationary _

attribute [local irreducible] close TwoSAT.solve learn

theorem loop_trial_refuted : (explore negativeQuery).2 = false := by
  have binary : Binary loopPlan := plan_binary _
  let f := tested negativeQuery
  have seed (a : Nat → Bool) (model : f.eval a = true) : a 1 = false :=
    read_unit (seed_in_trial loopPlan (1,false)) model
  have aOn : (1,false) ∈ close (plant negativeQuery) :=
    (explored_forced (l := (1,false)) (m := (1,false)) binary (by decide +kernel)).mpr seed
  have bGate : [(4,true),(11,true)] ∈ f :=
    gate_in_trial (q := negativeQuery) (l := (1,false)) aOn (by decide +kernel)
  have pin4 : [(4,false)] ∈ f := old_in_trial (p := loopPlan) (l := (1,false)) (by decide +kernel)
  have stepB (a : Nat → Bool) (model : f.eval a = true) : a 11 = true :=
    read_pair bGate model (read_unit pin4 model)
  have bOn : (11,true) ∈ close (plant negativeQuery) :=
    (explored_forced (l := (1,false)) (m := (11,true)) binary (by decide +kernel)).mpr stepB
  have cGate : [(7,false),(21,false)] ∈ f :=
    gate_in_trial (q := negativeQuery) (l := (11,true)) bOn (by decide +kernel)
  have pin7 : [(7,true)] ∈ f := old_in_trial (p := loopPlan) (l := (1,false)) (by decide +kernel)
  have stepC (a : Nat → Bool) (model : f.eval a = true) : a 21 = false :=
    read_pair cGate model (read_unit pin7 model)
  have finalRow : [(21,true),(1,true)] ∈ f :=
    old_in_trial (p := loopPlan) (l := (1,false)) (by decide +kernel)
  apply Bool.eq_false_iff.mpr
  intro accepts
  obtain ⟨a,model⟩ := (explore_feasible binary (1,false)).mp accepts
  have conflict : a 1 = true := read_pair finalRow model (stepC a model)
  simp [seed a model] at conflict

theorem loop_learns_unit : [(1,true)] ∈ learn loopPlan := by
  unfold learn
  refine List.mem_flatMap.mpr ⟨(1,false),by decide +kernel,?_⟩
  have failed : (explore (loopPlan,(1,false))).2 = false := loop_trial_refuted
  unfold trial emit
  rw [if_neg (Bool.eq_false_iff.mp failed)]
  exact List.mem_cons_self

private def enriched := augment loop
private def enrichedPlan := makePlan enriched

theorem loop_grounds_all :
    (1,true) ∈ close enrichedPlan ∧ (11,false) ∈ close enrichedPlan ∧ (21,false) ∈ close enrichedPlan := by
  have binary : Binary enrichedPlan := plan_binary _
  have pin : [(1,true)] ∈ basis enrichedPlan (close enrichedPlan) :=
    outside_to_basis (q := enriched) (List.mem_append_right _ loop_learns_unit) (Nat.le_succ 1)
  have ab : [(1,false),(11,false)] ∈ basis enrichedPlan (close enrichedPlan) :=
    outside_to_basis (q := enriched)
      (List.mem_append_left _ (by decide +kernel : [(1,false),(11,false)] ∈ loop.1)) (Nat.le_refl 2)
  have bc : [(11,true),(21,false)] ∈ basis enrichedPlan (close enrichedPlan) :=
    outside_to_basis (q := enriched)
      (List.mem_append_left _ (by decide +kernel : [(11,true),(21,false)] ∈ loop.1)) (Nat.le_refl 2)
  have aOn (a : Nat → Bool) (model : (basis enrichedPlan (close enrichedPlan)).eval a = true) :
      a 1 = true := read_unit pin model
  have bOn (a : Nat → Bool) (model : (basis enrichedPlan (close enrichedPlan)).eval a = true) :
      a 11 = false := read_pair ab model (aOn a model)
  have cOn (a : Nat → Bool) (model : (basis enrichedPlan (close enrichedPlan)).eval a = true) :
      a 21 = false := read_pair bc model (bOn a model)
  exact ⟨(closed_forced binary (by decide +kernel)).mpr aOn,
    (closed_forced binary (by decide +kernel)).mpr bOn,
    (closed_forced binary (by decide +kernel)).mpr cOn⟩

theorem loop_binary : ∀ r ∈ resolve loop,r.length ≤ 2 := by
  change ∀ r ∈ Feedback.resolve enriched,r.length ≤ 2
  apply Feedback.resolve_binary (q := enriched)
  · intro r used
    rcases List.mem_append.mp used with outside | derived
    · have width : ∀ c ∈ loop.1,c.length ≤ 2 := by decide +kernel
      exact width r outside
    · exact learn_width derived
  · intro found inside
    change ∃ b : Bool,(found.2,b) ∈ close enrichedPlan
    have key : ∀ p ∈ loop.2,p.2 = 1 ∨ p.2 = 11 ∨ p.2 = 21 := by decide +kernel
    rcases key found inside with first | mid | last
    · refine ⟨true,?_⟩
      rw [first]
      exact loop_grounds_all.1
    · refine ⟨false,?_⟩
      rw [mid]
      exact loop_grounds_all.2.1
    · refine ⟨false,?_⟩
      rw [last]
      exact loop_grounds_all.2.2

private def winner := assumption [1,2,3,7,8,9,14,15,16]

theorem loop_solved : decideSubstituted (resolve loop) = some true := by
  have model : (resolve loop).eval winner = true :=
    (resolve_exact loop.1 sites winner).mpr ⟨by decide +kernel,by decide +kernel⟩
  have narrow := (ClauseMinimum.narrow_exact _).mpr loop_binary
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨loop_binary,winner,model⟩
  unfold decideSubstituted
  rw [if_pos narrow,yes]

private def plainLo := assumption [5,6,7,11,12,13,14,15,16]
private def plainHi := assumption [1,2,3,7,8,9,21,22,23]

theorem plain_all_trials_survive : ∀ l ∈ plainPlan.1.2,(explore (plainPlan,l)).2 = true := by
  intro l inside
  have covers : ∀ m ∈ plainPlan.1.2,m.eval plainLo = true ∨ m.eval plainHi = true := by decide +kernel
  have actual (a : Nat → Bool)
      (base : (frame plain).eval a = true)
      (cells : ∀ s ∈ sites,(packet s).eval a = true)
      (on : l.eval a = true) : (explore (plainPlan,l)).2 = true := by
    exact (explore_feasible (plan_binary _) l).mpr
      ⟨a,tested_sound base (fun _ seen => (located_sound seen cells).symm)
        (fun p seen => cells p.1 (located_iff.mp seen).1) on⟩
  rcases covers l inside with low | high
  · exact actual plainLo (by decide +kernel) (by decide +kernel) low
  · exact actual plainHi (by decide +kernel) (by decide +kernel) high

private theorem learned_holds (outer : CNF Nat) (ss : List Site) (a : Nat → Bool)
    (exteriorModel : outer.eval a = true) (cells : ∀ s ∈ ss,(packet s).eval a = true) :
    Holds (close (makePlan (augment (outer,locate ss)))) a := by
  let q : Base := (outer,locate ss)
  have base : (frame q).eval a = true := good_frame exteriorModel cells
  have ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1) := fun _ seen => (located_sound seen cells).symm
  have packets : ∀ p ∈ q.2,(packet p.1).eval a = true :=
    fun p seen => cells p.1 (located_iff.mp seen).1
  have clauses : (learn (makePlan q)).eval a = true :=
    learn_sound (q := (frame q,q.2)) base ties packets
  have bigOuter : (augment q).1.eval a = true := by
    change (outer ++ learn (makePlan q)).eval a = true
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨exteriorModel,clauses⟩
  exact close_sound (q := (frame (augment q),(augment q).2)) (good_frame bigOuter cells) ties packets

private theorem deck_after_augment (q : Base) :
    (makePlan (augment q)).1.2 = (makePlan q).1.2 := rfl

theorem plain_no_new_marks : close (makePlan (augment plain)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l known
  have key := (close_bounded (makePlan (augment plain))).subset known
  rw [deck_after_augment] at key
  have contradicts : ∀ m ∈ plainPlan.1.2,plainLo m.1 ≠ m.2 ∨ plainHi m.1 ≠ m.2 := by decide +kernel
  have mLo : Holds (close (makePlan (augment plain))) plainLo :=
    learned_holds plain.1 sites plainLo (by decide +kernel) (by decide +kernel)
  have mHi : Holds (close (makePlan (augment plain))) plainHi :=
    learned_holds plain.1 sites plainHi (by decide +kernel) (by decide +kernel)
  rcases contradicts l key with fails | fails
  · exact fails (mLo l known)
  · exact fails (mHi l known)

private theorem has_dormant_when_empty {q : Base} {r : Clause Nat}
    (empty : close (makePlan q) = []) (live : r ∈ dormant (q.2,[])) :
    r ∈ Feedback.resolve q := by
  change r ∈ render ((frame q,q.2),gateRows q.2,close (makePlan q))
  rw [empty]
  exact List.mem_append_right (frame q ++ units [] ++ activeRows (gateRows q.2,[])) live

theorem plain_keeps_ternary : (resolve plain).any (fun r => r.length > 2) = true := by
  let row : Clause Nat := [(1,true),(4,true),(5,true)]
  have live : row ∈ dormant (plain.2,[]) := by decide +kernel
  have member : row ∈ Feedback.resolve (augment plain) :=
    has_dormant_when_empty (q := augment plain) plain_no_new_marks live
  exact List.any_eq_true.mpr ⟨row,member,by decide +kernel⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Controls
