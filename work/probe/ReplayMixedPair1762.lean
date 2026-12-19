import ModThreeMixedPairFeedback

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.Replay

open Cslib.Logic.PL Cslib.Complexity
open BinaryBankHull (Banks Models names)
open GuardedCoreProjection (Projects)
open CoordinateMasks (coordinates)
open Signatures (trace prepare prepare_exact)
open PinSummary.ExteriorScope

set_option maxHeartbeats 450000
set_option maxRecDepth 12000

/- The four pivot readings are x=a+b, y=a+c, z=a+d, w=b+c.
The column order is x,y,z,w,a,b,c,d. -/
def input : Input := ⟨8,[
  ⟨[1,0,0,0,2,2,0,0],0⟩,
  ⟨[0,1,0,0,2,0,2,0],0⟩,
  ⟨[0,0,1,0,2,0,0,2],0⟩,
  ⟨[0,0,0,1,0,2,2,0],0⟩]⟩

private def base : System := coordinates input.width (trace input.width input.rows)
private def preparedRows : System := [
  ⟨[0,0,0,0,1,1,0,0],0⟩,
  ⟨[0,0,0,0,1,0,1,0],0⟩,
  ⟨[0,0,0,0,1,0,0,1],0⟩,
  ⟨[0,0,0,0,0,1,1,0],0⟩,
  ⟨[0,0,0,0,1,0,0,0],0⟩,
  ⟨[0,0,0,0,0,1,0,0],0⟩,
  ⟨[0,0,0,0,0,0,1,0],0⟩,
  ⟨[0,0,0,0,0,0,0,1],0⟩]

private theorem base_shape : base = preparedRows := by decide +kernel
private theorem base_available : base.all PairMasks.available = true := by rw [base_shape]; decide +kernel

private def cfg := Relative.Feedback.setup input.width base
private def ctx := PairMasks.Contract.core base
private def first : Clause Nat := [(0,true),(1,true)]
private def second : Clause Nat := [(2,false),(3,true)]
private def control : Clause Nat := [(2,true),(3,true)]
private def yesSide : CNF Nat := [first,second]
private def noSide : CNF Nat := [first,control]

private def sideA : CNF Nat := [[(4,false),(5,false)],[(4,false),(6,false)]]
private def sideB : CNF Nat := [[(4,false),(7,false)],[(5,false),(6,false)]]
private def known : CNF Nat := sideA ++ sideB
private def want : CNF Nat := known ++ [[(5,true),(6,true)]]

private def localA : Banks := [sideA ++ [[(4,true),(5,true)]],sideA ++ [[(4,true),(6,true)]]]
private def localB : Banks := [sideB ++ [[(4,true),(7,false)],[(4,false),(7,true)]],sideB ++ [[(5,true),(6,true)]]]
private def localC : Banks := [sideB ++ [[(4,true),(7,true)]],sideB ++ [[(5,true),(6,true)]]]

private theorem ctx_shape : ctx = known := by unfold ctx; rw [base_shape]; decide +kernel
private theorem bank_first : Split.banks base first = localA := by rw [base_shape]; decide +kernel
private theorem bank_second : Split.banks base second = localB := by rw [base_shape]; decide +kernel
private theorem bank_control : Split.banks base control = localC := by rw [base_shape]; decide +kernel
private theorem ready_first : Split.ready base first = true := by rw [base_shape]; decide +kernel
private theorem ready_second : Split.ready base second = true := by rw [base_shape]; decide +kernel
private theorem ready_control : Split.ready base control = true := by rw [base_shape]; decide +kernel
private theorem ctx_thin : ∀ d ∈ ctx,d.length ≤ 2 := PairMasks.Contract.core_width base

theorem no_alias_shortcut : AliasResolution.rewriteSide input.width base yesSide = yesSide := by
  rw [base_shape]
  decide +kernel

private def only (js : List Nat) (v : Nat) := js.contains v

private theorem majority_single : (fun v => BoundaryStates.majority (only [4] v) (only [5] v) (only [6] v)) = only [] := by
  funext v
  by_cases a : v = 4 <;> by_cases b : v = 5 <;> by_cases c : v = 6 <;>
    simp_all [only,BoundaryStates.majority]

private theorem majority_related : (fun v => BoundaryStates.majority (only [] v) (only [5,7] v) (only [6,7] v)) = only [7] := by
  funext v
  by_cases b : v = 5 <;> by_cases c : v = 6 <;> by_cases d : v = 7 <;>
    simp_all [only,BoundaryStates.majority]

private theorem no_majority {fs : Banks} {x y z median : Nat → Bool}
    (eq : (fun i => BoundaryStates.majority (x i) (y i) (z i)) = median)
    (hx : CNF.eval x ctx = true) (hy : CNF.eval y ctx = true) (hz : CNF.eval z ctx = true)
    (mx : Models fs x) (my : Models fs y) (mz : Models fs z) (bad : ¬ Models fs median) :
    ¬ BoundaryStates.MajorityClosed (RelativeModels ctx fs) := by
  intro close
  have answer := close x y z ⟨x,hx,mx,fun _ _ => rfl⟩ ⟨y,hy,my,fun _ _ => rfl⟩ ⟨z,hz,mz,fun _ _ => rfl⟩
  rw [eq] at answer
  obtain ⟨b,_,hb,same⟩ := answer
  exact bad ((BinaryBankHull.agrees_on_names same).mp hb)

private theorem common_context {j : Nat} (single : j = 4 ∨ j = 5 ∨ j = 6) : ctx.eval (only [j]) = true := by
  rw [ctx_shape]
  rcases single with rfl | rfl | rfl <;> decide +kernel

private theorem first_singles {j : Nat} (single : j = 4 ∨ j = 5 ∨ j = 6) : Models (Split.banks base first) (only [j]) := by
  rw [bank_first]
  unfold Models
  rcases single with rfl | rfl | rfl <;> decide +kernel

private theorem control_singles {j : Nat} (single : j = 4 ∨ j = 5 ∨ j = 6) : Models (Split.banks base control) (only [j]) := by
  rw [bank_control]
  unfold Models
  rcases single with rfl | rfl | rfl <;> decide +kernel

private theorem empty_first : ¬ Models (Split.banks base first) (only []) := by
  rw [bank_first]
  unfold Models
  decide +kernel

private theorem empty_control : ¬ Models (Split.banks base control) (only []) := by
  rw [bank_control]
  unfold Models
  decide +kernel

private theorem first_no : ¬ BoundaryStates.MajorityClosed (RelativeModels ctx (Split.banks base first)) :=
  no_majority (fs := Split.banks base first) majority_single
    (common_context (by simp)) (common_context (by simp)) (common_context (by simp))
    (first_singles (by simp)) (first_singles (by simp)) (first_singles (by simp)) empty_first

private theorem second_no : ¬ BoundaryStates.MajorityClosed (RelativeModels ctx (Split.banks base second)) := by
  apply no_majority (fs := Split.banks base second) majority_related
  · rw [ctx_shape]; decide +kernel
  · rw [ctx_shape]; decide +kernel
  · rw [ctx_shape]; decide +kernel
  · rw [bank_second]; unfold Models; decide +kernel
  · rw [bank_second]; unfold Models; decide +kernel
  · rw [bank_second]; unfold Models; decide +kernel
  · rw [bank_second]; unfold Models; decide +kernel

private theorem control_no : ¬ BoundaryStates.MajorityClosed (RelativeModels ctx (Split.banks base control)) :=
  no_majority (fs := Split.banks base control) majority_single
    (common_context (by simp)) (common_context (by simp)) (common_context (by simp))
    (control_singles (by simp)) (control_singles (by simp)) (control_singles (by simp)) empty_control

attribute [local irreducible] Relative.plan PairHull.plan GuardImplicationTable.build

private theorem single_refuses (f : CNF Nat) {c : Clause Nat} (ready : Split.ready base c = true)
    (no : ¬ BoundaryStates.MajorityClosed (RelativeModels ctx (Split.banks base c))) :
    Relative.Feedback.offer cfg ([],f) c = none := by
  change Relative.plan (GuardImplicationTable.build (ctx ++ [])) base c = none
  rw [List.append_nil]
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro out hit
  exact no ((Relative.plan_iff (g := ctx) (base := base) (c := c) ctx_thin ready).mp ⟨out,hit⟩)

private theorem yes_single_fixed : Relative.Feedback.step cfg ([],yesSide) = ([],yesSide) := by
  apply (Relative.Feedback.step_stuck cfg ([],yesSide)).mpr
  intro d hd
  simp only [yesSide,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact single_refuses yesSide ready_first first_no
  · exact single_refuses yesSide ready_second second_no

private theorem no_single_fixed : Relative.Feedback.step cfg ([],noSide) = ([],noSide) := by
  apply (Relative.Feedback.step_stuck cfg ([],noSide)).mpr
  intro d hd
  simp only [noSide,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact single_refuses noSide ready_first first_no
  · exact single_refuses noSide ready_control control_no

theorem prior_fixed_point : Relative.Feedback.close cfg yesSide = ([],yesSide) :=
  Function.iterate_fixed yes_single_fixed yesSide.length

private abbrev joined := meet (Split.banks base first) (Split.banks base second)

private theorem all_ports : ctx.vars ⊆ names joined := by
  change CNF.vars ctx ⊆ names (meet (Split.banks base first) (Split.banks base second))
  rw [ctx_shape,bank_first,bank_second]
  decide +kernel

private theorem on_ports {g : CNF Nat} {fs : Banks} (subset : g.vars ⊆ names fs) (a : Nat → Bool) :
    RelativeModels g fs a ↔ g.eval a = true ∧ Models fs a := by
  constructor
  · rintro ⟨b,hb,m,same⟩
    have eq := CNF.eval_congr (fun i hi => same i (subset hi))
    exact ⟨eq ▸ hb,(BinaryBankHull.agrees_on_names same).mp m⟩
  · rintro ⟨ha,m⟩
    exact ⟨a,ha,m,fun _ _ => rfl⟩

theorem positive_joint_exact (a : Nat → Bool) : RelativeModels ctx joined a ↔ want.eval a = true := by
  rw [on_ports all_ports]
  change ctx.eval a = true ∧ Models (meet (Split.banks base first) (Split.banks base second)) a ↔ _
  rw [meet_models,ctx_shape,bank_first,bank_second]
  cases ha : a 4 <;> cases hb : a 5 <;> cases hc : a 6 <;> cases hd : a 7 <;>
    simp [known,want,sideA,sideB,localA,localB,Models,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Literal.eval,ha,hb,hc,hd]

private theorem closed_of_exact {rel : (Nat → Bool) → Prop} {g : CNF Nat} (thin : ∀ d ∈ g,d.length ≤ 2)
    (yes : ∀ a : Nat → Bool,rel a ↔ g.eval a = true) : BoundaryStates.MajorityClosed rel := by
  intro a b c ha hb hc
  exact (yes _).mpr (BinaryCoreSummary.widthTwo_majority g thin a b c
    ((yes a).mp ha) ((yes b).mp hb) ((yes c).mp hc))

private theorem joined_closed : BoundaryStates.MajorityClosed (RelativeModels ctx joined) :=
  closed_of_exact (rel := RelativeModels ctx joined) (g := want) (by decide +kernel) positive_joint_exact

private theorem small {c d : Clause Nat} (a : Split.ready base c = true) (b : Split.ready base d = true) :
    (Split.banks base c).length * (Split.banks base d).length ≤ 4 := Nat.mul_le_mul (bins_small a) (bins_small b)

theorem positive_selects : (select cfg ([],yesSide)).isSome = true := by
  obtain ⟨out,picked⟩ := (PairHull.plan_iff (g := ctx) (left := Split.banks base first)
    (right := Split.banks base second) ctx_thin (small ready_first ready_second)
    (Split.banks_width base first) (Split.banks_width base second)).mpr joined_closed
  apply select_finds (p := cfg) (s := ([],yesSide)) (c := first) (d := second) (g := out)
    (by simp [yesSide]) (by simp [yesSide]) (by decide) ready_first ready_second
  change PairHull.plan (GuardImplicationTable.build (ctx ++ []))
    (Split.banks base first) (Split.banks base second) = some out
  simpa only [List.append_nil] using picked

private theorem no_pair_closed :
    ¬ BoundaryStates.MajorityClosed (RelativeModels ctx (meet (Split.banks base first) (Split.banks base control))) := by
  apply no_majority (fs := meet (Split.banks base first) (Split.banks base control)) majority_single
    (common_context (by simp)) (common_context (by simp)) (common_context (by simp))
  · exact (meet_models ..).mpr ⟨first_singles (by simp),control_singles (by simp)⟩
  · exact (meet_models ..).mpr ⟨first_singles (by simp),control_singles (by simp)⟩
  · exact (meet_models ..).mpr ⟨first_singles (by simp),control_singles (by simp)⟩
  · exact fun h => empty_first ((meet_models ..).mp h).1

private theorem no_pair_closed_swap :
    ¬ BoundaryStates.MajorityClosed (RelativeModels ctx (meet (Split.banks base control) (Split.banks base first))) := by
  apply no_majority (fs := meet (Split.banks base control) (Split.banks base first)) majority_single
    (common_context (by simp)) (common_context (by simp)) (common_context (by simp))
  · exact (meet_models ..).mpr ⟨control_singles (by simp),first_singles (by simp)⟩
  · exact (meet_models ..).mpr ⟨control_singles (by simp),first_singles (by simp)⟩
  · exact (meet_models ..).mpr ⟨control_singles (by simp),first_singles (by simp)⟩
  · exact fun h => empty_first ((meet_models ..).mp h).2

theorem control_no_aux : ¬ ∃ q : CNF Nat,(∀ r ∈ q,r.length ≤ 2) ∧ ∀ a : Nat → Bool,
    Projects q (names (meet (Split.banks base first) (Split.banks base control))) a ↔
      RelativeModels ctx (meet (Split.banks base first) (Split.banks base control)) a := by
  intro yes
  have found := (PairHull.plan_iff_aux (g := ctx) (left := Split.banks base first) (right := Split.banks base control)
    ctx_thin (small ready_first ready_control)
    (Split.banks_width base first) (Split.banks_width base control)).mpr yes
  exact no_pair_closed ((PairHull.plan_iff (g := ctx) (left := Split.banks base first) (right := Split.banks base control)
    ctx_thin (small ready_first ready_control)
    (Split.banks_width base first) (Split.banks_width base control)).mp found)

private theorem empty_after_pair {p : Relative.Feedback.Setup} {c d : Clause Nat} {t : Ticket}
    (hit : select p ([],[c,d]) = some t) : (install p ([],[c,d]) t).2 = [] := by
  rcases t with ⟨x,y,g⟩
  obtain ⟨hx,hy,ne,_,_,_⟩ := select_spec hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (ne rfl).elim
  · simp [install,discard]
  · simp [install,discard]
  · exact (ne rfl).elim

private theorem step_when_singles_fixed {p : Relative.Feedback.Setup} {s : Relative.Feedback.State}
    (h : Relative.Feedback.step p s = s) : step p s = pairStep p s := by
  simp [step,h]

private theorem yes_step_empty : (step cfg ([],yesSide)).2 = [] := by
  rw [step_when_singles_fixed yes_single_fixed]
  cases hit : select cfg ([],yesSide) with
  | none =>
    have impossible := positive_selects
    rw [hit] at impossible
    contradiction
  | some t =>
    have actual : (install cfg ([],yesSide) t).2 = [] :=
      empty_after_pair (p := cfg) (c := first) (d := second) (t := t) hit
    simpa only [pairStep,hit,Option.elim_some] using actual

private theorem close_of_two {p : Relative.Feedback.Setup} {f : CNF Nat} (two : f.length = 2)
    (done : (step p ([],f)).2 = []) : (close p f).2 = [] := by
  let s := step p ([],f)
  have halt : step p s = s := by
    rcases strict_or_fixed p s with short | equal
    · change s.2 = [] at done
      rw [done] at short
      exact (Nat.not_lt_zero _ short).elim
    · exact equal
  unfold close
  rw [two,Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_zero_apply]
  change (step p s).2 = []
  exact (congrArg Prod.snd halt).trans done

theorem positive_clears : (close cfg yesSide).2 = [] := close_of_two (p := cfg) (f := yesSide) rfl yes_step_empty

private theorem joint_rejects {c d : Clause Nat} (hc : Split.ready base c = true) (hd : Split.ready base d = true)
    (no : ¬ BoundaryStates.MajorityClosed (RelativeModels ctx (meet (Split.banks base c) (Split.banks base d))))
    {out : CNF Nat} (hit : PairHull.plan (GuardImplicationTable.build (context cfg ([],noSide)))
      (Split.banks base c) (Split.banks base d) = some out) : False := by
  change PairHull.plan (GuardImplicationTable.build (ctx ++ [])) _ _ = _ at hit
  rw [List.append_nil] at hit
  exact no ((PairHull.plan_iff (g := ctx) (left := Split.banks base c) (right := Split.banks base d) ctx_thin
    (small hc hd) (Split.banks_width base c) (Split.banks_width base d)).mp ⟨out,hit⟩)

private theorem no_select : select cfg ([],noSide) = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  rintro ⟨c,d,g⟩ hit
  obtain ⟨hc,hd,ne,rc,rd,found⟩ := select_spec hit
  simp only [noSide,List.mem_cons,List.not_mem_nil,or_false] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact ne rfl
  · exact joint_rejects ready_first ready_control no_pair_closed found
  · exact joint_rejects ready_control ready_first no_pair_closed_swap found
  · exact ne rfl

theorem control_fixed_point : close cfg noSide = ([],noSide) := by
  have stable : step cfg ([],noSide) = ([],noSide) := by
    rw [step_when_singles_fixed no_single_fixed]
    simp only [pairStep,no_select,Option.elim_none]
  exact Function.iterate_fixed stable noSide.length

private theorem source_model : Sat (input,yesSide) := by
  refine ⟨only [0,3,5],?_⟩
  change Holds input.rows (PairMasks.seed input.width (only [0,3,5])) ∧ yesSide.eval (only [0,3,5]) = true
  unfold Holds
  decide +kernel

attribute [local irreducible] firstPass verdict solve close AliasResolution.rewriteSide in
private theorem direct_sat {q : Problem} {f : CNF Nat}
    (checked : (ModThreeDense.checks q.1 && checkSide q.1.width q.2) = true) (model : Sat q)
    (rewritten : AliasResolution.rewriteSide q.1.width (coordinates q.1.width (trace q.1.width q.1.rows)) q.2 = f)
    (thin : (coordinates q.1.width (trace q.1.width q.1.rows)).all PairMasks.available = true)
    (done : (close (Relative.Feedback.setup q.1.width (coordinates q.1.width (trace q.1.width q.1.rows))) f).2 = []) :
    solve q = some true := by
  let n := q.1.width
  let ps := trace n q.1.rows
  let base := coordinates n ps
  let s := close (Relative.Feedback.setup n base) f
  let g := PairMasks.Contract.core base ++ s.1
  have w : Width n q.1.rows := by
    simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp checked).1
  have possible : ModThreeDense.decide q.1 = true := by
    obtain ⟨a,ha,_⟩ := model
    exact (ModThreeDense.decide_exact q.1).mpr ⟨w,PairMasks.seed n a,by simp [PairMasks.seed,n],ha⟩
  have prepared : prepare q.1 = some ps := by simp only [prepare_exact q.1 w,possible,ite_true,ps,n]
  have acknowledged : Relative.Feedback.finish n base s = some (TwoSAT.solve g) := by
    change s.2 = [] at done
    change base.all PairMasks.available = true at thin
    simp only [Relative.Feedback.finish,done,List.isEmpty_nil,thin,Bool.and_self,ite_true,g]
  have trial : firstPass n base q.2 = some (TwoSAT.solve g) := by
    unfold firstPass
    change AliasResolution.rewriteSide n base q.2 = f at rewritten
    rw [rewritten]
    exact acknowledged
  have pass : verdict n ps q.2 = some (TwoSAT.solve g) := by
    unfold verdict
    change (firstPass n base q.2).orElse _ = _
    simp only [trial,Option.orElse_some]
  have answered : solve q = some (TwoSAT.solve g) := by
    simpa only [solve,checked,ite_true,prepared,Option.elim_some,n] using pass
  exact answered.trans (congrArg some ((solve_exact answered).mpr model))

theorem positive_solves : solve (input,yesSide) = some true :=
  direct_sat (q := (input,yesSide)) (f := yesSide) (by decide +kernel) source_model
    no_alias_shortcut base_available positive_clears

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.Replay
