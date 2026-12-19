import ModThreeMixedAliasResolution

namespace CanonicalResidual.ModThreeDense.MixedMasks.AliasResolution.Replay

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (coordinates)
open Signatures (trace prepare prepare_exact)
open PinSummary.ExteriorScope

set_option maxHeartbeats 500000
set_option maxRecDepth 12000

/- Column order x,y,u,v,a,b,c,d. The last two pivot equations read
u=1-a-b and v=1-c-d. The first two read x=a+b and y=c+d. -/
def input : Input := ⟨8,[
  ⟨[1,0,0,0,2,2,0,0],0⟩,
  ⟨[0,1,0,0,0,0,2,2],0⟩,
  ⟨[0,0,1,0,1,1,0,0],1⟩,
  ⟨[0,0,0,1,0,0,1,1],1⟩]⟩

private def base : System := coordinates input.width (trace input.width input.rows)
private def ctx : CNF Nat := PairMasks.Contract.core base
private def cfg := Relative.Feedback.setup input.width base
private def first : Clause Nat := [(0,true),(1,true)]
private def second : Clause Nat := [(2,true),(3,false)]
private def control : Clause Nat := [(2,false),(3,false)]
private def positive : CNF Nat := [first,second]
private def negative : CNF Nat := [first,control]
private def units : CNF Nat := [[(1,true)],[(3,false)]]

private def preparedRows : System := [
  ⟨[0,0,0,0,1,1,0,0],0⟩,
  ⟨[0,0,0,0,0,0,1,1],0⟩,
  ⟨[0,0,0,0,2,2,0,0],2⟩,
  ⟨[0,0,0,0,0,0,2,2],2⟩,
  ⟨[0,0,0,0,1,0,0,0],0⟩,
  ⟨[0,0,0,0,0,1,0,0],0⟩,
  ⟨[0,0,0,0,0,0,1,0],0⟩,
  ⟨[0,0,0,0,0,0,0,1],0⟩]

private theorem base_shape : base = preparedRows := by decide +kernel

private def guard : CNF Nat := [[(4,false),(5,false)],[(6,false),(7,false)]]

private theorem ctx_shape : ctx = guard ++ guard := by
  unfold ctx
  rw [base_shape]
  decide +kernel

theorem positive_rewrites : rewriteSide input.width base positive = units := by
  rw [base_shape]
  decide +kernel

theorem control_unchanged : rewriteSide input.width base negative = negative := by
  rw [base_shape]
  decide +kernel

private theorem base_width : Width input.width base := PairMasks.coordinate_width _ _
private theorem base_available : base.all PairMasks.available = true := by rw [base_shape]; decide +kernel
private theorem ctx_thin : ∀ d ∈ ctx,d.length ≤ 2 := PairMasks.Contract.core_width base
private theorem first_ready : Split.ready base first = true := by rw [base_shape]; decide +kernel
private theorem second_ready : Split.ready base second = true := by rw [base_shape]; decide +kernel
private theorem control_ready : Split.ready base control = true := by rw [base_shape]; decide +kernel

private theorem context_truth (a : Nat → Bool) : ctx.eval a = true ↔
    ∀ r ∈ base,value r (PairMasks.seed input.width a) ≠ 2 := by
  rw [ctx,PairMasks.Contract.core,CNF.eval_flatMap_eq_true_iff]
  exact forall₂_congr fun r hr => PairMasks.rowsFor_eval (base_width r hr)
    (List.all_eq_true.mp base_available r hr) a

private def only (js : List Nat) (i : Nat) : Bool := js.contains i
private def localMask (c : Clause Nat) (a : Nat → Bool) : Prop :=
  Good input.width base (PairMasks.seed input.width a) c

private theorem relative_yes {c : Clause Nat} (ready : Split.ready base c = true)
    {a : Nat → Bool} (ha : ctx.eval a = true) (ok : localMask c a) :
    Relative.RelativeModels ctx (Split.banks base c) a :=
  ⟨a,ha,(Split.banks_exact base_width ready a ((context_truth a).mp ha)).mpr ok,fun _ _ => rfl⟩

private theorem relative_no {c : Clause Nat} (ready : Split.ready base c = true)
    {a : Nat → Bool} (ha : ctx.eval a = true) (bad : ¬ localMask c a) :
    ¬ Relative.RelativeModels ctx (Split.banks base c) a := by
  rintro ⟨b,_,ok,agrees⟩
  have atA := (BinaryBankHull.agrees_on_names agrees).mp ok
  exact bad ((Split.banks_exact base_width ready a ((context_truth a).mp ha)).mp atA)

private theorem nonmajority {c : Clause Nat} (ready : Split.ready base c = true)
    {a b d median : Nat → Bool} (med : (fun v => BoundaryStates.majority (a v) (b v) (d v)) = median)
    (ctxA : ctx.eval a = true) (ctxB : ctx.eval b = true) (ctxD : ctx.eval d = true)
    (ctxM : ctx.eval median = true) (aGood : localMask c a) (bGood : localMask c b) (dGood : localMask c d)
    (mBad : ¬ localMask c median) : ¬ BoundaryStates.MajorityClosed (Relative.RelativeModels ctx (Split.banks base c)) := by
  intro close
  have passed := close a b d (relative_yes ready ctxA aGood) (relative_yes ready ctxB bGood)
    (relative_yes ready ctxD dGood)
  rw [med] at passed
  exact relative_no ready ctxM mBad passed

private theorem separate_majority :
    (fun v => BoundaryStates.majority (only [4] v) (only [5] v) (only [6] v)) = only [] := by
  funext v
  by_cases a : v = 4 <;> by_cases b : v = 5 <;> by_cases c : v = 6 <;>
    simp_all [only,BoundaryStates.majority]

private theorem crossed_majority :
    (fun v => BoundaryStates.majority (only [] v) (only [4,6] v) (only [4,7] v)) = only [4] := by
  funext v
  by_cases a : v = 4 <;> by_cases b : v = 6 <;> by_cases c : v = 7 <;>
    simp_all [only,BoundaryStates.majority]

/- Keep the three majority witnesses and their rejected majority explicit. -/
private theorem first_nonmajority : ¬ BoundaryStates.MajorityClosed (Relative.RelativeModels ctx (Split.banks base first)) :=
  nonmajority (c := first) first_ready separate_majority
    (by rw [ctx_shape]; decide +kernel) (by rw [ctx_shape]; decide +kernel)
    (by rw [ctx_shape]; decide +kernel) (by rw [ctx_shape]; decide +kernel)
    (by unfold localMask Good; rw [base_shape]; decide +kernel) (by unfold localMask Good; rw [base_shape]; decide +kernel)
    (by unfold localMask Good; rw [base_shape]; decide +kernel) (by unfold localMask Good; rw [base_shape]; decide +kernel)

private theorem second_nonmajority : ¬ BoundaryStates.MajorityClosed (Relative.RelativeModels ctx (Split.banks base second)) :=
  nonmajority (c := second) second_ready crossed_majority
    (by rw [ctx_shape]; decide +kernel) (by rw [ctx_shape]; decide +kernel)
    (by rw [ctx_shape]; decide +kernel) (by rw [ctx_shape]; decide +kernel)
    (by unfold localMask Good; rw [base_shape]; decide +kernel) (by unfold localMask Good; rw [base_shape]; decide +kernel)
    (by unfold localMask Good; rw [base_shape]; decide +kernel) (by unfold localMask Good; rw [base_shape]; decide +kernel)

private theorem control_nonmajority : ¬ BoundaryStates.MajorityClosed (Relative.RelativeModels ctx (Split.banks base control)) :=
  nonmajority (c := control) control_ready separate_majority
    (by rw [ctx_shape]; decide +kernel) (by rw [ctx_shape]; decide +kernel)
    (by rw [ctx_shape]; decide +kernel) (by rw [ctx_shape]; decide +kernel)
    (by unfold localMask Good; rw [base_shape]; decide +kernel) (by unfold localMask Good; rw [base_shape]; decide +kernel)
    (by unfold localMask Good; rw [base_shape]; decide +kernel) (by unfold localMask Good; rw [base_shape]; decide +kernel)

attribute [local irreducible] Relative.plan GuardImplicationTable.build

private theorem refuses (f : CNF Nat) {c : Clause Nat} (ready : Split.ready base c = true)
    (no : ¬ BoundaryStates.MajorityClosed (Relative.RelativeModels ctx (Split.banks base c))) :
    Relative.Feedback.offer cfg ([],f) c = none := by
  change Relative.plan (GuardImplicationTable.build (ctx ++ [])) base c = none
  rw [List.append_nil]
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro out found
  exact no ((Relative.plan_iff (g := ctx) (base := base) (c := c) ctx_thin ready).mp ⟨out,found⟩)

private theorem no_update {p : Relative.Feedback.Setup} {f : CNF Nat}
    (miss : ∀ d ∈ f,Relative.Feedback.offer p ([],f) d = none) : Relative.Feedback.close p f = ([],f) := by
  exact Function.iterate_fixed ((Relative.Feedback.step_stuck p ([],f)).mpr miss) f.length

theorem positive_previously_stuck : Relative.Feedback.close cfg positive = ([],positive) := by
  apply no_update
  intro d hd
  simp only [positive,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact refuses positive first_ready first_nonmajority
  · exact refuses positive second_ready second_nonmajority

theorem control_previously_stuck : Relative.Feedback.close cfg negative = ([],negative) := by
  apply no_update
  intro d hd
  simp only [negative,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact refuses negative first_ready first_nonmajority
  · exact refuses negative control_ready control_nonmajority

private theorem control_duplicate (a : Nat → Bool) (ha : ctx.eval a = true) :
    localMask control a ↔ localMask first a := by
  have lk : literal input.width base (2,false) = literal input.width base (0,true) := by
    rw [base_shape]
    decide +kernel
  have rk : literal input.width base (3,false) = literal input.width base (1,true) := by
    rw [base_shape]
    decide +kernel
  have g := (context_truth a).mp ha
  have u := ordered_good base_width (PairMasks.seed input.width a) g
    (c := control) (l := (2,false)) (r := (3,false)) (by decide +kernel)
  have v := ordered_good base_width (PairMasks.seed input.width a) g
    (c := first) (l := (0,true)) (r := (1,true)) (by decide +kernel)
  change Good input.width base (PairMasks.seed input.width a) control ↔
    Good input.width base (PairMasks.seed input.width a) first
  rw [u,v,lk,rk]

private def ports : List Nat := BinaryBankHull.names (Split.banks base first)

def controlJoint (a : Nat → Bool) : Prop :=
  ∃ b, ctx.eval b = true ∧ localMask first b ∧ localMask control b ∧ GuardedCoreProjection.Agree ports b a

theorem control_joint_exact (a : Nat → Bool) :
    controlJoint a ↔ Relative.RelativeModels ctx (Split.banks base first) a := by
  constructor
  · rintro ⟨b,hb,firstOk,_,same⟩
    exact ⟨b,hb,(Split.banks_exact base_width first_ready b ((context_truth b).mp hb)).mpr firstOk,same⟩
  · rintro ⟨b,hb,localOk,same⟩
    have firstOk := (Split.banks_exact base_width first_ready b ((context_truth b).mp hb)).mp localOk
    exact ⟨b,hb,firstOk,(control_duplicate b hb).mpr firstOk,same⟩

theorem control_joint_no_aux : ¬ ∃ g : CNF Nat,(∀ d ∈ g,d.length ≤ 2) ∧ ∀ a : Nat → Bool,
    GuardedCoreProjection.Projects g ports a ↔ controlJoint a := by
  rintro ⟨g,thin,related⟩
  apply first_nonmajority
  intro a b c ha hb hc
  have eq (a : Nat → Bool) := (related a).trans (control_joint_exact a)
  exact (eq _).mp (BinaryCoreSummary.projected_majority g ports thin a b c
    ((eq a).mpr ha) ((eq b).mpr hb) ((eq c).mpr hc))

private theorem singleton_closed (g h : CNF Nat) (wg : ∀ d ∈ g,d.length ≤ 2)
    (wh : ∀ d ∈ h,d.length ≤ 2) : BoundaryStates.MajorityClosed (Relative.RelativeModels g [h]) := by
  let keep := BinaryBankHull.names [h]
  have exact (a : Nat → Bool) : Relative.RelativeModels g [h] a ↔ GuardedCoreProjection.Projects (g ++ h) keep a := by
    constructor
    · rintro ⟨b,hb,⟨bank,found,ok⟩,agree⟩
      obtain rfl := List.mem_singleton.mp found
      exact ⟨b,by simp only [CNF.eval_append,hb,ok,Bool.and_self],agree⟩
    · rintro ⟨b,hb,agree⟩
      rw [CNF.eval_append,Bool.and_eq_true] at hb
      exact ⟨b,hb.1,⟨h,List.mem_cons_self,hb.2⟩,agree⟩
  have thin (d : Clause Nat) (hd : d ∈ g ++ h) : d.length ≤ 2 :=
    (List.mem_append.mp hd).elim (wg d) (wh d)
  intro a b c ha hb hc
  exact (exact _).mpr (BinaryCoreSummary.projected_majority (g ++ h) keep thin a b c
    ((exact a).mp ha) ((exact b).mp hb) ((exact c).mp hc))

private theorem accepts_unit {l : Literal Nat} (ready : Split.ready base [l] = true) :
    ∃ out,Relative.Feedback.offer cfg ([],units) [l] = some out := by
  let h := Split.guard base [l] ++ PairMasks.rowsFor (Split.demand (Split.fetch base l) l.2)
  have shape : Split.banks base [l] = [h] := rfl
  have thin : ∀ d ∈ h,d.length ≤ 2 := Split.banks_width base [l] h (shape ▸ List.mem_cons_self)
  have closed : BoundaryStates.MajorityClosed (Relative.RelativeModels ctx (Split.banks base [l])) := by
    rw [shape]
    exact singleton_closed ctx h ctx_thin thin
  change ∃ out,Relative.plan (GuardImplicationTable.build (ctx ++ [])) base [l] = some out
  rw [List.append_nil]
  exact (Relative.plan_iff (g := ctx) (base := base) (c := [l]) ctx_thin ready).mpr closed

private theorem empties {p : Relative.Feedback.Setup} {f : CNF Nat} (two : f.length = 2)
    (accepts : ∀ c ∈ f,∃ out,Relative.Feedback.offer p ([],f) c = some out) :
    (Relative.Feedback.close p f).2 = [] := by
  let start : Relative.Feedback.State := ([],f)
  let s := Relative.Feedback.step p start
  have pendingNone : Relative.Feedback.pending (Relative.Feedback.report p start) = [] := by
    rw [Relative.Feedback.pending_filter,List.filter_eq_nil_iff]
    intro d hd
    obtain ⟨out,h⟩ := accepts d hd
    change ¬ (Relative.Feedback.offer p ([],f) d).isNone = true
    rw [h]
    simp
  have shorter : (Relative.Feedback.pending (Relative.Feedback.report p start)).length < start.2.length := by
    change _ < f.length
    rw [pendingNone,two]
    exact Nat.zero_lt_succ 1
  have done : s.2 = [] := by
    unfold s Relative.Feedback.step
    rw [ite_eq_left shorter,pendingNone]
  have fixed : Relative.Feedback.step p s = s := by
    apply (Relative.Feedback.step_stuck p s).mpr
    intro d hd
    rw [done] at hd
    exact (List.not_mem_nil hd).elim
  unfold Relative.Feedback.close
  rw [two,Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_zero_apply]
  change (Relative.Feedback.step p s).2 = []
  exact (congrArg Prod.snd fixed).trans done

theorem units_clear : (Relative.Feedback.close cfg units).2 = [] := by
  apply empties (p := cfg) (f := units) rfl
  intro d hd
  simp only [units,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact accepts_unit (l := (1,true)) (by rw [base_shape]; decide +kernel)
  · exact accepts_unit (l := (3,false)) (by rw [base_shape]; decide +kernel)

private theorem source_model : Sat (input,positive) := by
  refine ⟨only [1,2,6],?_⟩
  change Holds input.rows (PairMasks.seed input.width (only [1,2,6])) ∧ positive.eval (only [1,2,6]) = true
  unfold Holds
  decide +kernel

attribute [local irreducible] rewriteSide Relative.Feedback.firstPass Relative.Feedback.verdict
  verdict solve Relative.Feedback.close in
private theorem solved_of_units {q : Problem} {f : CNF Nat}
    (checked : (ModThreeDense.checks q.1 && checkSide q.1.width q.2) = true)
    (model : Sat q)
    (rewritten : rewriteSide q.1.width (coordinates q.1.width (trace q.1.width q.1.rows)) q.2 = f)
    (thin : (coordinates q.1.width (trace q.1.width q.1.rows)).all PairMasks.available = true)
    (empt : (Relative.Feedback.close (Relative.Feedback.setup q.1.width
      (coordinates q.1.width (trace q.1.width q.1.rows))) f).2 = []) : solve q = some true := by
  let n := q.1.width
  let ps := trace n q.1.rows
  let base := coordinates n ps
  let g := PairMasks.Contract.core base ++ (Relative.Feedback.close (Relative.Feedback.setup n base) f).1
  have w : Width n q.1.rows := by
    simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp checked).1
  have possible : ModThreeDense.decide q.1 = true := by
    obtain ⟨a,ha,_⟩ := model
    exact (ModThreeDense.decide_exact q.1).mpr ⟨w,PairMasks.seed n a,by simp [PairMasks.seed,n],ha⟩
  have prepared : prepare q.1 = some ps := by simp only [prepare_exact q.1 w,possible,ite_true,ps,n]
  have direct : Relative.Feedback.firstPass n base f = some (TwoSAT.solve g) :=
    Relative.Feedback.closes_binary thin empt
  have feedback : Relative.Feedback.verdict n ps f = some (TwoSAT.solve g) := by
    unfold Relative.Feedback.verdict
    change (Relative.Feedback.firstPass n base f).orElse _ = _
    simp only [direct,Option.orElse_some]
  have pass : verdict n ps q.2 = some (TwoSAT.solve g) := by
    unfold verdict
    change (Relative.Feedback.verdict n ps (rewriteSide n base q.2)).orElse _ = _
    change rewriteSide n base q.2 = f at rewritten
    simp only [rewritten,feedback,Option.orElse_some]
  have answered : solve q = some (TwoSAT.solve g) := by
    simpa only [solve,checked,ite_true,prepared,Option.elim_some,n] using pass
  exact answered.trans (congrArg some ((solve_exact answered).mpr model))

theorem positive_solves : solve (input,positive) = some true :=
  solved_of_units (q := (input,positive)) (f := units) (by decide +kernel)
    source_model positive_rewrites base_available units_clear

end CanonicalResidual.ModThreeDense.MixedMasks.AliasResolution.Replay
