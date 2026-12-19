import ModThreeMixedFeedback
import ReplayMixedSplit1758

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.Feedback.Replay

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (coordinates active)
open Signatures (trace prepare prepare_exact)
open PinSummary.ExteriorScope
open GuardedCoreProjection (Projects Agree)

set_option maxHeartbeats 500000
set_option maxRecDepth 12000
attribute [local irreducible] Relative.plan GuardImplicationTable.build

abbrev input := Split.Replay.longer
private def base := coordinates input.width (trace input.width input.rows)
private def cfg := setup input.width base
private def wide : Clause Nat := Split.Replay.separate
private def banks := Split.banks base wide
private def guard : CNF Nat := [[(2,false),(3,false)],[(4,false),(5,false)]]
private def arrow₁ : Clause Nat := [(3,false),(4,true)]
private def arrow₂ : Clause Nat := [(5,false),(2,true)]
private def expected : CNF Nat := guard ++ [[(2,true),(4,true)]]
private def feed (cs : CNF Nat) : State := ([],wide :: cs)
private def next (cs : CNF Nat) : State := step cfg (feed cs)
private def ambient (cs : CNF Nat) : CNF Nat := cfg.2.2 ++ (next cs).1

private theorem wide_ready : Split.ready base wide = true := by decide +kernel
private theorem guard_shape : PairMasks.Contract.core base = guard := by decide +kernel
private theorem scope : BinaryBankHull.names banks = [2,3,4,5] := by decide +kernel
private theorem width : Width input.width base := PairMasks.coordinate_width _ _

private theorem bank_eval (a : Nat → Bool) : BinaryBankHull.Models banks a ↔ guard.eval a = true ∧
    (a 2 = true ∨ a 3 = true ∨ a 4 = true ∨ a 5 = true) := by
  have shape : banks = [guard ++ [[(2,true),(3,true)]],guard ++ [[(4,true),(5,true)]]] := by decide +kernel
  rw [shape]
  simp only [BinaryBankHull.Models,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left,
    CNF.eval_append,Bool.and_eq_true,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Bool.or_eq_true,Bool.and_true,Literal.eval,beq_true]
  tauto

private theorem relative_parts (g : CNF Nat) (bs : BinaryBankHull.Banks) (a : Nat → Bool) :
    RelativeModels g bs a ↔ Projects g (BinaryBankHull.names bs) a ∧ BinaryBankHull.Models bs a := by
  constructor
  · rintro ⟨b,hb,yes,agree⟩
    exact ⟨⟨b,hb,agree⟩,(BinaryBankHull.agrees_on_names agree).mp yes⟩
  · rintro ⟨⟨b,hb,agree⟩,yes⟩
    exact ⟨b,hb,(BinaryBankHull.agrees_on_names agree).mpr yes,agree⟩

private theorem supported {g : CNF Nat} (reads : g.vars ⊆ BinaryBankHull.names banks) (a : Nat → Bool) :
    RelativeModels g banks a ↔ g.eval a = true ∧ BinaryBankHull.Models banks a := by
  rw [relative_parts]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨b,hb,same⟩
    exact (CNF.eval_congr (fun v hv => same v (reads hv))) ▸ hb
  · exact fun yes => ⟨a,yes,fun _ _ => rfl⟩

private theorem reaches {g h : CNF Nat} (eq : ∀ a : Nat → Bool,g.eval a = true ↔ h.eval a = true)
    (a : Nat → Bool) : RelativeModels g banks a ↔ RelativeModels h banks a := by
  exact exists_congr fun b => and_congr (eq b) Iff.rfl

private def single (j : Nat) (i : Nat) : Bool := i == j

private theorem median_zero : (fun i => BoundaryStates.majority (single 2 i) (single 4 i) (single 5 i)) =
    fun _ => false := by
  funext i
  by_cases h₂ : i = 2 <;> by_cases h₄ : i = 4 <;> by_cases h₅ : i = 5 <;>
    simp_all [single,BoundaryStates.majority]

private theorem nonmajority {g : CNF Nat} (h₂ : g.eval (single 2) = true)
    (h₄ : g.eval (single 4) = true) (h₅ : g.eval (single 5) = true) :
    ¬ BoundaryStates.MajorityClosed (RelativeModels g banks) := by
  intro close
  have t₂ : RelativeModels g banks (single 2) :=
    ⟨single 2,h₂,(bank_eval _).mpr (by decide +kernel),fun _ _ => rfl⟩
  have t₄ : RelativeModels g banks (single 4) :=
    ⟨single 4,h₄,(bank_eval _).mpr (by decide +kernel),fun _ _ => rfl⟩
  have t₅ : RelativeModels g banks (single 5) :=
    ⟨single 5,h₅,(bank_eval _).mpr (by decide +kernel),fun _ _ => rfl⟩
  have broken := close _ _ _ t₂ t₄ t₅
  rw [median_zero] at broken
  have inferred := (bank_eval _).mp ((relative_parts ..).mp broken).2
  simpa using inferred.2

theorem initial_refuses (f : CNF Nat) : offer cfg (feed f) wide = none := by
  have binary : ∀ d ∈ guard,d.length ≤ 2 := by decide +kernel
  have no : ¬ BoundaryStates.MajorityClosed (RelativeModels guard banks) :=
    nonmajority (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change Relative.plan (GuardImplicationTable.build (PairMasks.Contract.core base ++ [])) base wide = none
  rw [List.append_nil,guard_shape]
  cases chosen : Relative.plan (GuardImplicationTable.build guard) base wide with
  | none => rfl
  | some out => exact (no ((plan_iff binary wide_ready).mp ⟨out,chosen⟩)).elim

private def Easy (d : Clause Nat) : Prop := d = arrow₁ ∨ d = arrow₂

private theorem easy_read {d : Clause Nat} (yes : Easy d) : Split.ready base d = true ∧ d.length ≤ 2 ∧
    ∀ a : Nat → Bool,BinaryBankHull.Models (Split.banks base d) a ↔ d.eval a = true := by
  rcases yes with rfl | rfl
  · refine ⟨by decide +kernel,by decide +kernel,fun a => ?_⟩
    have shape : Split.banks base arrow₁ = [[[(3,false)]],[[(4,true)]]] := by decide +kernel
    rw [shape]
    simp [BinaryBankHull.Models,arrow₁,CNF.eval_cons,Clause.eval_cons,Literal.eval]
  · refine ⟨by decide +kernel,by decide +kernel,fun a => ?_⟩
    have shape : Split.banks base arrow₂ = [[[(5,false)]],[[(2,true)]]] := by decide +kernel
    rw [shape]
    simp [BinaryBankHull.Models,arrow₂,CNF.eval_cons,Clause.eval_cons,Literal.eval]

private theorem easy_offer (f : CNF Nat) {d : Clause Nat} (easy : Easy d) :
    ∃ out,offer cfg (feed f) d = some out ∧ ∀ a : Nat → Bool,guard.eval a = true →
      (out.eval a = true ↔ d.eval a = true) := by
  obtain ⟨ready,short,read⟩ := easy_read easy
  have binary : ∀ d ∈ guard,d.length ≤ 2 := by decide +kernel
  have closed : BoundaryStates.MajorityClosed (RelativeModels guard (Split.banks base d)) := by
    intro a b c ha hb hc
    have A := (relative_parts ..).mp ha
    have B := (relative_parts ..).mp hb
    have C := (relative_parts ..).mp hc
    have width : ∀ r ∈ ([d] : CNF Nat),r.length ≤ 2 := by simpa using short
    have readOne (a : Nat → Bool) : BinaryBankHull.Models (Split.banks base d) a ↔ CNF.eval a [d] = true := by
      simpa [CNF.eval_cons,CNF.eval_nil] using read a
    exact (relative_parts ..).mpr ⟨BinaryCoreSummary.projected_majority guard _ binary a b c A.1 B.1 C.1,
      (readOne _).mpr (BinaryCoreSummary.widthTwo_majority [d] width a b c
        ((readOne _).mp A.2) ((readOne _).mp B.2) ((readOne _).mp C.2))⟩
  obtain ⟨g,found⟩ := (Relative.plan_iff binary ready).mpr closed
  have pick : offer cfg (feed f) d = some g := by
    change Relative.plan (GuardImplicationTable.build (PairMasks.Contract.core base ++ [])) base d = some g
    simpa only [List.append_nil,guard_shape] using found
  refine ⟨g,pick,fun a ha => (Relative.plan_exact binary found a).trans ?_⟩
  rw [relative_parts,and_iff_right (show Projects guard (BinaryBankHull.names (Split.banks base d)) a from
    ⟨a,ha,fun _ _ => rfl⟩)]
  exact read a

attribute [local irreducible] step report grants pending absorb

theorem first_round {f : CNF Nat} (nonempty : f ≠ []) (easy : ∀ d ∈ f,Easy d) :
    (next f).2 = [wide] ∧ ∀ a : Nat → Bool,(ambient f).eval a = true ↔ CNF.eval a (guard ++ f) = true := by
  let rs := report cfg (feed f)
  have stays : pending rs = [wide] := by
    rw [pending_filter]
    have empty : f.filter (fun c => (offer cfg (feed f) c).isNone) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro d hd
      obtain ⟨g,hit,_⟩ := easy_offer f (easy d hd)
      simp [hit]
    change (wide :: f).filter (fun d => (offer cfg (feed f) d).isNone) = [wide]
    simp only [List.filter_cons,initial_refuses,Option.isNone_none,ite_true,empty]
  have smaller : (pending rs).length < (feed f).2.length := by
    rw [stays]
    cases f with
    | nil => exact (nonempty rfl).elim
    | cons d tail => simp [feed]
  have shape : next f = (absorb cfg.1 [] (grants rs),[wide]) := by
    unfold next step
    change (if (pending rs).length < (feed f).2.length then
      (absorb cfg.1 [] (grants rs),pending rs) else feed f) = _
    rw [ite_eq_left smaller,stays]
  refine ⟨congrArg Prod.snd shape,fun a => ?_⟩
  have stored {d : Clause Nat} : d ∈ absorb cfg.1 [] (grants rs) ↔ d ∈ grants rs := by
    simp only [absorb,List.mem_filter,List.contains_iff_mem,Bool.or_eq_true,List.not_mem_nil,false_or]
    constructor
    · exact And.right
    · intro used
      obtain ⟨c,_,g,hit,hd⟩ := grants_spec.mp used
      exact ⟨offer_scope width hit hd,used⟩
  unfold ambient
  rw [shape]
  change CNF.eval a (PairMasks.Contract.core base ++ absorb cfg.1 [] (grants rs)) = true ↔ _
  rw [guard_shape,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true]
  apply and_congr_right
  intro ha
  constructor
  · intro facts
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨g,hit,exactly⟩ := easy_offer f (easy c hc)
    apply (exactly a ha).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun d hd => (CNF.eval_eq_true_iff ..).mp facts d
      (stored.mpr (grants_spec.mpr ⟨c,List.mem_cons_of_mem _ hc,g,hit,hd⟩))
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro d hd
    obtain ⟨c,hc,g,hit,used⟩ := grants_spec.mp (stored.mp hd)
    rcases List.mem_cons.mp hc with same | extra
    · rw [same,initial_refuses] at hit
      contradiction
    · obtain ⟨out,found,exactly⟩ := easy_offer f (easy c extra)
      have same : out = g := Option.some.inj (found.symm.trans hit)
      subst out
      exact (CNF.eval_eq_true_iff ..).mp ((exactly a ha).mpr ((CNF.eval_eq_true_iff ..).mp model c extra)) d used

private theorem one_settings : ∀ d ∈ ([arrow₁] : CNF Nat),Easy d := by simp [Easy]
private theorem both_settings : ∀ d ∈ ([arrow₁,arrow₂] : CNF Nat),Easy d := by simp [Easy,or_comm]

private theorem ambient_thin (f : CNF Nat) : ∀ d ∈ ambient f,d.length ≤ 2 := by
  intro d hd
  rcases List.mem_append.mp hd with core | added
  · exact PairMasks.Contract.core_width base d core
  · have found := (step_store (p := cfg) (s := feed f) (List.nil_sublist _)).subset added
    exact ((BinaryCoreSummary.catalog_spec _ _).mp found).1

private theorem both_scope : CNF.vars (guard ++ [arrow₁,arrow₂]) ⊆ BinaryBankHull.names banks := by
  rw [scope]
  decide +kernel

private theorem both_truth (a : Nat → Bool) :
    RelativeModels (guard ++ [arrow₁,arrow₂]) banks a ↔ expected.eval a = true := by
  rw [supported both_scope,bank_eval]
  cases ha : a 2 <;> cases hb : a 3 <;> cases hc : a 4 <;> cases hd : a 5 <;>
    simp [expected,guard,arrow₁,arrow₂,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Literal.eval,ha,hb,hc,hd]

private theorem one_stage : (next [arrow₁]).2 = [wide] ∧ ∀ a : Nat → Bool,
    (ambient [arrow₁]).eval a = true ↔ CNF.eval a (guard ++ [arrow₁]) = true :=
  first_round (f := [arrow₁]) (by simp) one_settings

private theorem one_still_nonmajority : ¬ BoundaryStates.MajorityClosed (RelativeModels (ambient [arrow₁]) banks) := by
  have x : CNF.eval (single 2) (guard ++ [arrow₁]) = true := by decide +kernel
  have y : CNF.eval (single 4) (guard ++ [arrow₁]) = true := by decide +kernel
  have z : CNF.eval (single 5) (guard ++ [arrow₁]) = true := by decide +kernel
  exact nonmajority ((one_stage.2 (single 2)).mpr x) ((one_stage.2 (single 4)).mpr y)
    ((one_stage.2 (single 5)).mpr z)

private theorem one_declines : offer cfg (next [arrow₁]) wide = none := by
  change Relative.plan (GuardImplicationTable.build (ambient [arrow₁])) base wide = none
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro out chosen
  exact one_still_nonmajority ((plan_iff (ambient_thin [arrow₁]) wide_ready).mp ⟨out,chosen⟩)

private theorem twice (p : Setup) (s : State) : (step p)^[2] s = step p (step p s) := by
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]

private theorem thrice (p : Setup) (s : State) : (step p)^[3] s = step p (step p (step p s)) := by
  rw [Function.iterate_succ_apply',twice]

private theorem two_pending {p : Setup} {d e : Clause Nat} {s : State}
    (scan : step p ([],[d,e]) = s) (stable : step p s = s) : (close p [d,e]).2 = s.2 := by
  unfold close
  rw [show ([d,e] : CNF Nat).length = 2 from rfl,twice,scan,stable]

private theorem three_pending {p : Setup} {d e r : Clause Nat} {s t : State}
    (scan : step p ([],[d,e,r]) = s) (nextScan : step p s = t) (stable : step p t = t) :
    (close p [d,e,r]).2 = t.2 := by
  unfold close
  rw [show ([d,e,r] : CNF Nat).length = 3 from rfl,thrice,scan,nextScan,stable]

theorem one_stalls : (close cfg [wide,arrow₁]).2 = [wide] := by
  have stuck : step cfg (next [arrow₁]) = next [arrow₁] := by
    apply (step_stuck cfg (next [arrow₁])).mpr
    intro d hd
    obtain rfl := List.mem_singleton.mp (one_stage.1 ▸ hd)
    exact one_declines
  exact (two_pending (p := cfg) (d := wide) (e := arrow₁) (s := next [arrow₁]) rfl stuck).trans one_stage.1

private def two : CNF Nat := [arrow₁,arrow₂]

private theorem two_stage : (next two).2 = [wide] ∧ ∀ a : Nat → Bool,
    (ambient two).eval a = true ↔ CNF.eval a (guard ++ two) = true :=
  first_round (f := two) (by simp [two]) both_settings

private theorem both_relative (a : Nat → Bool) : RelativeModels (ambient two) banks a ↔ expected.eval a = true :=
  (reaches (g := ambient two) (h := guard ++ two) two_stage.2 a).trans (both_truth a)

private theorem closed_of_exact {relation : (Nat → Bool) → Prop} {g : CNF Nat}
    (thin : ∀ d ∈ g,d.length ≤ 2) (exactly : ∀ a : Nat → Bool,relation a ↔ g.eval a = true) :
    BoundaryStates.MajorityClosed relation := by
  intro a b c ha hb hc
  exact (exactly _).mpr (BinaryCoreSummary.widthTwo_majority g thin a b c
    ((exactly a).mp ha) ((exactly b).mp hb) ((exactly c).mp hc))

private theorem both_closed : BoundaryStates.MajorityClosed (RelativeModels (ambient two) banks) :=
  closed_of_exact (relation := RelativeModels (ambient two) banks) (g := expected) (by decide +kernel) both_relative

private theorem both_select : ∃ out,offer cfg (next two) wide = some out := by
  change ∃ out,Relative.plan (GuardImplicationTable.build (ambient two)) base wide = some out
  exact (Relative.plan_iff (g := ambient two) (base := base) (c := wide) (ambient_thin two) wide_ready).mpr both_closed

private theorem clears_one {p : Setup} {s : State} {d : Clause Nat} {g : CNF Nat}
    (only : s.2 = [d]) (hit : offer p s d = some g) : (step p s).2 = [] := by
  have empty : pending (report p s) = [] := by
    rw [pending_filter,only]
    simp [hit]
  have shrink : (pending (report p s)).length < s.2.length := by
    rw [empty,only]
    exact Nat.zero_lt_succ 0
  unfold step
  rw [ite_eq_left shrink,empty]

private theorem both_second_empty : (step cfg (next two)).2 = [] := by
  obtain ⟨out,hit⟩ := both_select
  exact clears_one (p := cfg) (s := next two) (d := wide) (g := out) two_stage.1 hit

private theorem stopped {p : Setup} {s : State} (empty : s.2 = []) : step p s = s := by
  apply (step_stuck p s).mpr
  intro d hd
  rw [empty] at hd
  exact (List.not_mem_nil hd).elim

private theorem first_state (f : CNF Nat) : step cfg ([],wide :: f) = next f := rfl

theorem both_finish : (close cfg [wide,arrow₁,arrow₂]).2 = [] := by
  have longer : (close cfg [wide,arrow₁,arrow₂]).2 = (step cfg (next two)).2 :=
    three_pending (p := cfg) (d := wide) (e := arrow₁) (r := arrow₂) (s := next two) (t := step cfg (next two))
      (first_state two) (Eq.refl _) (stopped (p := cfg) (s := step cfg (next two)) both_second_empty)
  exact longer.trans both_second_empty

private def side : CNF Nat := [wide,arrow₁,arrow₂]

private theorem source_model : Sat (input,side) := by
  refine ⟨fun i => i == 0 || i == 2,?_⟩
  change Holds input.rows (PairMasks.seed input.width (fun i => i == 0 || i == 2)) ∧
    side.eval (fun i => i == 0 || i == 2) = true
  unfold Holds
  decide +kernel

attribute [local irreducible] close firstPass verdict solve in
private theorem direct_sat {q : Problem}
    (checked : (ModThreeDense.checks q.1 && checkSide q.1.width q.2) = true)
    (low : (coordinates q.1.width (trace q.1.width q.1.rows)).all PairMasks.available = true)
    (empty : (close (setup q.1.width (coordinates q.1.width (trace q.1.width q.1.rows))) q.2).2 = [])
    (model : Sat q) : solve q = some true := by
  let n := q.1.width
  let ps := trace n q.1.rows
  let board := coordinates n ps
  let g := PairMasks.Contract.core board ++ (close (setup n board) q.2).1
  have w : Width n q.1.rows := by
    simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp checked).1
  have possible : ModThreeDense.decide q.1 = true := by
    obtain ⟨a,ha,_⟩ := model
    exact (ModThreeDense.decide_exact q.1).mpr ⟨w,PairMasks.seed n a,by simp [PairMasks.seed,n],ha⟩
  have prepared : prepare q.1 = some ps := by
    simp only [prepare_exact q.1 w,possible,ite_true,ps,n]
  have answered : solve q = some (TwoSAT.solve g) := by
    have direct : firstPass n board q.2 = some (TwoSAT.solve g) := closes_binary low empty
    have pass : verdict n ps q.2 = some (TwoSAT.solve g) := by
      unfold verdict
      change (firstPass n board q.2).orElse _ = _
      simp only [direct,Option.orElse_some]
    simpa only [solve,checked,ite_true,prepared,Option.elim_some,n] using pass
  exact answered.trans (congrArg some ((solve_exact answered).mpr model))

theorem both_solve : solve (input,side) = some true :=
  direct_sat (q := (input,side)) (by decide +kernel) (by decide +kernel) both_finish source_model

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.Feedback.Replay
