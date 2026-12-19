import ModThreeMixedExclusiveChoice

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveChoice.Replay

open Cslib.Logic.PL Cslib.Complexity
open BinaryBankHull (Banks Models)
open PairHull.FeedbackPairs (context)
open PinSummary.ExteriorScope
open BoundaryStates (MajorityClosed)

set_option maxHeartbeats 600000
set_option maxRecDepth 14000

private def size : Nat := 15
private def free : Scope := [10,11,12,13,14]
private def edges : List (Nat × Nat) :=
  [(10,11),(10,12),(10,13),(10,14),(11,12),(11,13),(11,14),(12,13),(12,14),(13,14)]

private def pairRead (p : Nat × Nat) : Row :=
  ⟨(List.range size).map (fun i => if i == p.1 || i == p.2 then 1 else 0),0⟩

private def identityRead (v : Nat) : Row :=
  ⟨(List.range size).map (fun i => if i == v then 1 else 0),0⟩

def base : System := edges.map pairRead ++ free.map identityRead

private def g : CNF Nat := PairMasks.Contract.core base
private def p := Relative.Feedback.setup size base
private def first : Clause Nat := [(0,true),(7,true)]
private def second : Clause Nat := [(1,true),(6,true)]
private def third : Clause Nat := [(2,true),(8,true)]
def trio : CNF Nat := [first,second,third]

private def expectedScopes : Demands := [[10,11,12,13],[10,12,11,14],[10,13,12,14]]

private theorem base_width : Width size base := by
  unfold Width
  decide +kernel
private theorem base_available : base.all PairMasks.available = true := by decide +kernel
private theorem g_width : ∀ c ∈ g,c.length ≤ 2 := PairMasks.Contract.core_width base
private theorem g_shape : g = edges.map (fun e => [(e.1,false),(e.2,false)]) := by decide +kernel
private theorem scope_shape : scopes size base trio = expectedScopes := by decide +kernel

theorem computed_intersection : intersection (labels (scopes size base trio)) (scopes size base trio) = [10,12] := by
  rw [scope_shape]
  decide +kernel

private theorem port_exact {v : Nat} : v ∈ labels (scopes size base trio) ↔ v ∈ free := by
  have eq : labels (scopes size base trio) = [11,10,13,12,14] := by rw [scope_shape]; decide +kernel
  rw [eq]
  simp only [free,List.mem_cons,List.not_mem_nil,or_false]
  tauto

private theorem edge_complete (i : Nat) (hi : i ∈ free) (j : Nat) (hj : j ∈ free) (ne : i ≠ j) :
    (i,j) ∈ edges ∨ (j,i) ∈ edges := by
  have finite : ∀ i ∈ free,∀ j ∈ free,i ≠ j → (i,j) ∈ edges ∨ (j,i) ∈ edges := by decide +kernel
  exact finite i hi j hj ne

private theorem mutex_model (a : Nat → Bool) (yes : g.eval a = true) : Exclusive (labels (scopes size base trio)) a := by
  intro i hi j hj xi xj
  by_contra ne
  have both := (CNF.eval_eq_true_iff ..).mp yes
  rw [g_shape] at both
  rcases edge_complete i (port_exact.mp hi) j (port_exact.mp hj) ne with one | other
  · have h := both [(i,false),(j,false)] (List.mem_map.mpr ⟨(i,j),one,rfl⟩)
    simp [Clause.eval_cons,Literal.eval,xi,xj] at h
  · have h := both [(j,false),(i,false)] (List.mem_map.mpr ⟨(j,i),other,rfl⟩)
    simp [Clause.eval_cons,Literal.eval,xi,xj] at h

private def one (i v : Nat) : Bool := v == i
private def zeroAssignment (_ : Nat) : Bool := false

private theorem zero_model : g.eval zeroAssignment = true := by rw [g_shape]; decide +kernel

private theorem one_model (i : Nat) : g.eval (one i) = true := by
  rw [g_shape,CNF.eval_eq_true_iff]
  intro d hd
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := List.mem_map.mp hd
  have distinct : ∀ e ∈ edges,e.1 ≠ e.2 := by decide +kernel
  by_cases h : x = i
  · have other : y ≠ i := fun eq => distinct (x,y) hx (h.trans eq.symm)
    simp [one,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,other]
  · simp [one,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]

private theorem supported (c : Clause Nat) (h : c ∈ trio) : usable size base c = true := by
  simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem subgroup (c : Clause Nat) (h : c ∈ trio) : Split.ready base c = true := by
  simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem demand_exact (c : Clause Nat) (hc : c ∈ trio) (a : Nat → Bool) (ha : g.eval a = true) :
    Models (Split.banks base c) a ↔ Hits (scopeFor size base c) a := by
  have baseOk : ∀ r ∈ base,value r (PairMasks.seed size a) ≠ 2 := by
    rw [g,PairMasks.Contract.core,CNF.eval_flatMap_eq_true_iff] at ha
    exact fun r hr => (PairMasks.rowsFor_eval (base_width r hr) (List.all_eq_true.mp base_available r hr) a).mp (ha r hr)
  have sub : scopeFor size base c ⊆ labels (scopes size base trio) :=
    fun _ hi => mem_labels.mpr ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,hi⟩
  have unique : Exclusive (scopeFor size base c) a := fun i hi j hj => mutex_model a ha i (sub hi) j (sub hj)
  exact (Split.banks_exact base_width (subgroup c hc) a baseOk).trans
    (selector_clause base_width (supported c hc) a unique)

private theorem three_majority_zero {i j k : Nat} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (fun v => BoundaryStates.majority (one i v) (one j v) (one k v)) = zeroAssignment := by
  funext v
  by_cases vi : v = i <;> by_cases vj : v = j <;> by_cases vk : v = k <;>
    simp_all [one,zeroAssignment,BoundaryStates.majority]

private theorem with_three {fs : Banks} {i j k : Nat} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (mi : Models fs (one i)) (mj : Models fs (one j)) (mk : Models fs (one k))
    (reject : ¬ Models fs zeroAssignment) : ¬ MajorityClosed (RelativeModels g fs) := by
  intro closed
  have m := closed (one i) (one j) (one k) ⟨one i,one_model i,mi,fun _ _ => rfl⟩
    ⟨one j,one_model j,mj,fun _ _ => rfl⟩ ⟨one k,one_model k,mk,fun _ _ => rfl⟩
  rw [three_majority_zero ij ik jk] at m
  obtain ⟨b,_,hb,same⟩ := m
  exact reject ((BinaryBankHull.agrees_on_names same).mp hb)

private theorem column_hit {c : Clause Nat} (hc : c ∈ trio) {i : Nat} (hi : i ∈ scopeFor size base c) :
    Models (Split.banks base c) (one i) := (demand_exact c hc (one i) (one_model i)).mpr ⟨i,hi,by simp [one]⟩

private theorem zero_reject {c : Clause Nat} (hc : c ∈ trio) : ¬ Models (Split.banks base c) zeroAssignment := by
  rintro h
  obtain ⟨_,_,impossible⟩ := (demand_exact c hc zeroAssignment zero_model).mp h
  contradiction

private theorem shared_three {c d : Clause Nat} (hc : c ∈ trio) (hd : d ∈ trio) (ne : c ≠ d) :
    ∃ i j k : Nat,i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ [i,j,k] ⊆ scopeFor size base c ∧ [i,j,k] ⊆ scopeFor size base d := by
  simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at hc hd
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact ⟨10,11,12,by decide +kernel⟩
  · exact ⟨10,12,13,by decide +kernel⟩
  · exact ⟨10,11,12,by decide +kernel⟩
  · exact (ne rfl).elim
  · exact ⟨10,12,14,by decide +kernel⟩
  · exact ⟨10,12,13,by decide +kernel⟩
  · exact ⟨10,12,14,by decide +kernel⟩
  · exact (ne rfl).elim

private theorem single_no {c : Clause Nat} (hc : c ∈ trio) :
    ¬ MajorityClosed (RelativeModels g (Split.banks base c)) := by
  have other (c : Clause Nat) (hc : c ∈ trio) : ∃ d ∈ trio,c ≠ d := by
    simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨second,by simp [trio],by decide⟩
    · exact ⟨first,by simp [trio],by decide⟩
    · exact ⟨first,by simp [trio],by decide⟩
  obtain ⟨d,hd,ne⟩ := other c hc
  obtain ⟨i,j,k,ij,ik,jk,sub,_⟩ := shared_three hc hd ne
  exact with_three (i := i) (j := j) (k := k) ij ik jk
    (column_hit hc (sub (by simp))) (column_hit hc (sub (by simp))) (column_hit hc (sub (by simp))) (zero_reject hc)

private theorem pair_no {c d : Clause Nat} (hc : c ∈ trio) (hd : d ∈ trio) (ne : c ≠ d) :
    ¬ MajorityClosed (RelativeModels g (PairHull.meet (Split.banks base c) (Split.banks base d))) := by
  obtain ⟨i,j,k,ij,ik,jk,sub,sub'⟩ := shared_three hc hd ne
  have yes {l : Nat} (hl : l ∈ [i,j,k]) : Models (PairHull.meet (Split.banks base c) (Split.banks base d)) (one l) :=
    (PairHull.meet_models ..).mpr ⟨column_hit hc (sub hl),column_hit hd (sub' hl)⟩
  exact with_three (i := i) (j := j) (k := k) ij ik jk (yes (by simp)) (yes (by simp)) (yes (by simp))
    (fun h => zero_reject hc ((PairHull.meet_models ..).mp h).1)

attribute [local irreducible] Relative.plan PairHull.plan GuardImplicationTable.build

private theorem single_fixed : Relative.Feedback.step p ([],trio) = ([],trio) := by
  apply (Relative.Feedback.step_stuck p ([],trio)).mpr
  intro c hc
  change Relative.plan (GuardImplicationTable.build (g ++ [])) base c = none
  rw [List.append_nil]
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro r hr
  exact single_no hc ((Relative.plan_iff (g := g) (base := base) (c := c) g_width (subgroup c hc)).mp ⟨r,hr⟩)

private theorem pair_fixed : PairHull.FeedbackPairs.select p ([],trio) = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  rintro ⟨c,d,r⟩ hit
  obtain ⟨hc,hd,ne,rc,rd,plan⟩ := PairHull.FeedbackPairs.select_spec hit
  change PairHull.plan (GuardImplicationTable.build (g ++ [])) (Split.banks base c) (Split.banks base d) = some r at plan
  rw [List.append_nil] at plan
  have small : (Split.banks base c).length * (Split.banks base d).length ≤ 4 :=
    Nat.mul_le_mul (PairHull.FeedbackPairs.bins_small rc) (PairHull.FeedbackPairs.bins_small rd)
  exact pair_no hc hd ne ((PairHull.plan_iff (g := g) (left := Split.banks base c) (right := Split.banks base d)
    g_width small (Split.banks_width base c) (Split.banks_width base d)).mp ⟨r,plan⟩)

theorem stalled_through_pairs : PairHull.FeedbackPairs.close p trio = ([],trio) := by
  have idle : PairHull.FeedbackPairs.step p ([],trio) = ([],trio) := by
    simp only [PairHull.FeedbackPairs.step,single_fixed,lt_self_iff_false,ite_false,
      PairHull.FeedbackPairs.pairStep,pair_fixed,Option.elim_none]
  exact Function.iterate_fixed idle trio.length

theorem selector_decides : finish size base ([],trio) = some true := by
  have view : trio.all (usable size base) = true := List.all_eq_true.mpr supported
  have choice := group_complete g_width view mutex_model
  rw [computed_intersection] at choice
  have chosen : group size base (GuardImplicationTable.build (context p ([],trio))) trio = some [10,12] := by
    change group size base (GuardImplicationTable.build (g ++ [])) trio = some [10,12]
    simpa only [List.append_nil] using choice
  have acceptTrue : accept (GuardImplicationTable.build (context p ([],trio))) [10,12] = true := by
    change accept (GuardImplicationTable.build (g ++ [])) [10,12] = true
    rw [List.append_nil]
    exact (accept_exact g_width [10,12]).mpr ⟨one 10,one_model 10,10,by simp,by simp [one]⟩
  exact (finish_with_choice (n := size) (base := base) (s := ([],trio)) base_available (by simp [trio]) chosen).trans
    (congrArg some acceptTrue)

theorem prepared_full_entry : firstPass size base trio = some true := by
  have noAlias : AliasResolution.rewriteSide size base trio = trio := by decide +kernel
  unfold firstPass
  rw [noAlias]
  change finish size base (PairHull.FeedbackPairs.close p trio) = some true
  rw [stalled_through_pairs]
  exact selector_decides

/- Drop the unused b+d coordinate mask. The demands still read the same
labels. The two units force a=c=false so the unrestricted intersection
rule would incorrectly give UNSAT. -/
private def controlBase := base.set 5 (zero size)
private def controlContext : CNF Nat := PairMasks.Contract.core controlBase ++ [[(10,false)],[(12,false)]]
private def bothOn (v : Nat) := v == 11 || v == 13

private theorem control_scopes : scopes size controlBase trio = expectedScopes := by decide +kernel
private theorem control_thin : ∀ q ∈ controlContext,q.length ≤ 2 := by
  intro q hq
  rcases List.mem_append.mp hq with old | pin
  · exact PairMasks.Contract.core_width controlBase q old
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at pin
    rcases pin with rfl | rfl <;> decide

private theorem both_model : controlContext.eval bothOn = true := by decide +kernel

theorem control_refuses : group size controlBase (GuardImplicationTable.build controlContext) trio = none := by
  let ds := scopes size controlBase trio
  have bad : ¬ Exclusive (labels ds) bothOn := by
    intro unique
    have left : 11 ∈ labels ds := by unfold ds; rw [control_scopes]; decide +kernel
    have right : 13 ∈ labels ds := by unfold ds; rw [control_scopes]; decide +kernel
    exact (by decide : (11 : Nat) ≠ 13) (unique 11 left 13 right rfl rfl)
  have no : ¬ check (GuardImplicationTable.build controlContext) (labels ds) = true :=
    fun hit => bad ((check_exact control_thin (labels ds)).mp hit bothOn both_model)
  unfold group
  split
  · change compress (GuardImplicationTable.build controlContext) ds = none
    simp only [compress,no,Bool.false_eq_true,ite_false]
  · rfl

theorem control_shortcut_changes_answer :
    (∃ a : Nat → Bool,controlContext.eval a = true ∧
      ∀ c ∈ trio,value (clause size controlBase c) (PairMasks.seed size a) ≠ 2) ∧
    ¬ ∃ a : Nat → Bool,controlContext.eval a = true ∧
      Hits (intersection (labels (scopes size controlBase trio)) (scopes size controlBase trio)) a := by
  constructor
  · refine ⟨bothOn,both_model,?_⟩
    decide +kernel
  · rintro ⟨a,model,i,hit,on⟩
    have choices : intersection (labels (scopes size controlBase trio)) (scopes size controlBase trio) = [10,12] := by
      rw [control_scopes,← scope_shape,computed_intersection]
    rw [choices] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    have excludes (v : Nat) (hx : [(v,false)] ∈ controlContext) : ¬ a v = true := by
      have off := (CNF.eval_eq_true_iff ..).mp model _ hx
      intro yes
      simp [Clause.eval_cons,Literal.eval,yes] at off
    rcases hit with rfl | rfl
    · exact excludes 10 (List.mem_append_right _ List.mem_cons_self) on
    · exact excludes 12 (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) on

def input : Input := ⟨size,edges.zipIdx.map fun (e,k) =>
  ⟨(List.range size).map (fun i => if i == k then 1 else if i == e.1 || i == e.2 then 2 else 0),0⟩⟩

theorem input_prepares : CoordinateMasks.coordinates input.width (Signatures.trace input.width input.rows) = base := by
  decide +kernel

private def sourceAssignment (v : Nat) : Bool := [0,1,2,3,10].contains v

private theorem source_sat : Sat (input,trio) := by
  refine ⟨sourceAssignment,?_⟩
  change Holds input.rows (PairMasks.seed input.width sourceAssignment) ∧ trio.eval sourceAssignment = true
  unfold Holds
  decide +kernel

attribute [local irreducible] firstPass verdict solve in
private theorem enters {q : Problem} (checked : (ModThreeDense.checks q.1 && checkSide q.1.width q.2) = true)
    (model : Sat q)
    (hit : firstPass q.1.width (CoordinateMasks.coordinates q.1.width (Signatures.trace q.1.width q.1.rows)) q.2 = some true) :
    solve q = some true := by
  let ps := Signatures.trace q.1.width q.1.rows
  have width : Width q.1.width q.1.rows := by
    simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp checked).1
  have possible : ModThreeDense.decide q.1 = true := by
    obtain ⟨a,ha,_⟩ := model
    exact (ModThreeDense.decide_exact q.1).mpr ⟨width,PairMasks.seed q.1.width a,by simp [PairMasks.seed],ha⟩
  have prep : Signatures.prepare q.1 = some ps := by simp only [Signatures.prepare_exact q.1 width,possible,ite_true,ps]
  have trial : verdict q.1.width ps q.2 = some true := by
    unfold verdict
    change firstPass q.1.width (CoordinateMasks.coordinates q.1.width ps) q.2 = some true at hit
    simp only [hit,Option.orElse_some]
  simpa only [solve,checked,ite_true,prep,Option.elim_some] using trial

theorem source_returns_sat : solve (input,trio) = some true := by
  apply enters (q := (input,trio)) (by decide +kernel) source_sat
  change firstPass input.width (CoordinateMasks.coordinates input.width (Signatures.trace input.width input.rows)) trio = some true
  rw [input_prepares]
  exact prepared_full_entry

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveChoice.Replay
