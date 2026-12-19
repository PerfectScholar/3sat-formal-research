import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateSharpCapacity

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

abbrev CliquePeelGuard := CliqueFactor→CliqueBank→Bool

def CliqueGuardSound (guard : CliquePeelGuard) : Prop :=
  ∀ b bs,cliqueBankValid (b::bs)=true → guard b bs=true → ∀ a : Nat→Bool,
    ∃ c : Nat→Bool,(∀ v∈cliqueBankNames bs,c v=a v) ∧
      energyCost c (uniform b.1 b.2)=(cliqueFactorFloor b:ℚ)

theorem clique_sharp_guard_sound : CliqueGuardSound cliqueSharpCanPeel := by
  intro b bs valid safe a
  have bits := List.all_eq_true.mp valid b (List.mem_cons_self)
  have both := Bool.and_eq_true_iff.mp bits
  have nd : b.1.Nodup := by
    rw [← beq_iff_eq.mp both.2]
    exact List.nodup_eraseDups _
  have nn : 0≤b.2 := of_decide_eq_true both.1
  by_cases pos : 0<b.2
  · exact (clique_private_sharp_capacity b bs nd pos).mp (of_decide_eq_true safe) a
  · have zero : b.2=0 := by omega
    have square := uniform_square a b.1 b.2
    rw [zero] at square
    norm_num at square
    exact ⟨a,fun _ _=>rfl,by simp [cliqueFactorFloor,minimum,zero]; linarith⟩

theorem clique_guard_peel_exact (guard : CliquePeelGuard) (sound : CliqueGuardSound guard)
    (b : CliqueFactor) (bs : CliqueBank) (t : Int)
    (valid : cliqueBankValid (b::bs)=true) (safe : guard b bs=true) :
    Feasible (t,cliqueBankRows (b::bs))↔Feasible (t-cliqueFactorFloor b,cliqueBankRows bs) := by
  have head : cliqueBankValid [b]=true := List.all_eq_true.mpr (fun c hc=>
    List.all_eq_true.mp valid c (by simp_all))
  have sumCost (a : Nat→Bool) : energyCost a (cliqueBankRows (b::bs))=
      energyCost a (uniform b.1 b.2)+energyCost a (cliqueBankRows bs) := by
    simp only [cliqueBankRows,List.flatMap_cons,energyCost,List.map_append,List.sum_append]
  constructor
  · rintro ⟨a,paid⟩
    have floor : (cliqueFactorFloor b:ℚ)≤energyCost a (uniform b.1 b.2) := by
      simpa [cliqueBankRows,cliqueBankFloor,energyCost] using clique_bank_floor [b] head a
    change energyCost a (cliqueBankRows (b::bs))≤(t:ℚ) at paid
    rw [sumCost] at paid
    refine ⟨a,?_⟩
    change energyCost a (cliqueBankRows bs)≤((t-cliqueFactorFloor b:Int):ℚ)
    rw [Int.cast_sub]
    linarith
  · rintro ⟨a,paid⟩
    obtain ⟨c,agree,floor⟩ := sound b bs valid safe a
    have same := clique_bank_cost_congr bs a c agree
    change energyCost a (cliqueBankRows bs)≤((t-cliqueFactorFloor b:Int):ℚ) at paid
    rw [Int.cast_sub] at paid
    refine ⟨c,?_⟩
    change energyCost c (cliqueBankRows (b::bs))≤(t:ℚ)
    rw [sumCost,floor,same]
    linarith

def cliquePeelChoiceWith (guard : CliquePeelGuard) (bs : CliqueBank) : Option CliqueFactor :=
  bs.find? fun b=>guard b (bs.erase b)

def cliquePeelStepWith (guard : CliquePeelGuard) (bs : CliqueBank) : CliqueBank :=
  (cliquePeelChoiceWith guard bs).elim bs (fun b=>bs.erase b)

theorem clique_peel_choice_with_spec {guard : CliquePeelGuard} {bs : CliqueBank} {b : CliqueFactor}
    (hit : cliquePeelChoiceWith guard bs=some b) :
    b∈bs ∧ guard b (bs.erase b)=true := by
  unfold cliquePeelChoiceWith at hit
  exact ⟨List.mem_of_find?_eq_some hit,List.find?_some (p:=fun x=>guard x (bs.erase x)) hit⟩

theorem clique_peel_step_with_sublist (guard : CliquePeelGuard) (bs : CliqueBank) :
    (cliquePeelStepWith guard bs).Sublist bs := by
  cases hit : cliquePeelChoiceWith guard bs <;> simp [cliquePeelStepWith,hit,List.erase_sublist]

theorem clique_peel_step_with_progress (guard : CliquePeelGuard) (bs : CliqueBank) :
    cliquePeelStepWith guard bs=bs∨(cliquePeelStepWith guard bs).length<bs.length := by
  cases hit : cliquePeelChoiceWith guard bs with
  | none => exact Or.inl (by simp [cliquePeelStepWith,hit])
  | some b =>
    have mem := (clique_peel_choice_with_spec hit).1
    right
    simp only [cliquePeelStepWith,hit,Option.elim_some,List.length_erase_of_mem mem]
    have positive : 0<bs.length := List.length_pos_of_mem mem
    omega

theorem clique_peel_step_with_exact (guard : CliquePeelGuard) (sound : CliqueGuardSound guard)
    (bs : CliqueBank) (t : Int) (valid : cliqueBankValid bs=true) :
    Feasible (t,cliqueBankRows bs)↔Feasible
      (t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelStepWith guard bs)),
        cliqueBankRows (cliquePeelStepWith guard bs)) := by
  cases hit : cliquePeelChoiceWith guard bs with
  | none => simp [cliquePeelStepWith,hit]
  | some b =>
    obtain ⟨mem,safe⟩ := clique_peel_choice_with_spec hit
    let rs := bs.erase b
    have perm : bs.Perm (b::rs) := List.perm_cons_erase mem
    have valid' : cliqueBankValid (b::rs)=true := by
      apply List.all_eq_true.mpr
      intro q hq
      exact List.all_eq_true.mp valid q (perm.mem_iff.mpr hq)
    have cost (a : Nat→Bool) : energyCost a (cliqueBankRows bs)=energyCost a (cliqueBankRows (b::rs)) := by
      simpa only [cliqueBankRows,energyCost] using
        ((perm.flatMap_right (fun (q : CliqueFactor)=>uniform q.1 q.2)).map (couplingCost a)).sum_eq
    have floor : cliqueBankFloor bs=cliqueFactorFloor b+cliqueBankFloor rs := (perm.map cliqueFactorFloor).sum_eq
    have eq : cliqueBankFloor bs-cliqueBankFloor rs=cliqueFactorFloor b := by omega
    have step : cliquePeelStepWith guard bs=rs := by simp [cliquePeelStepWith,hit,rs]
    rw [step,eq]
    exact (exists_congr (fun a=>by rw [cost])).trans (clique_guard_peel_exact guard sound b rs t valid' safe)

def cliquePeelRunWith (guard : CliquePeelGuard) (bs : CliqueBank) : CliqueBank :=
  (cliquePeelStepWith guard)^[bs.length] bs

theorem clique_peel_iterate_with_sublist (guard : CliquePeelGuard) (bs : CliqueBank) (k : Nat) :
    ((cliquePeelStepWith guard)^[k] bs).Sublist bs := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih => rw [Function.iterate_succ_apply']; exact (clique_peel_step_with_sublist guard _).trans ih

theorem clique_peel_iterate_with_exact (guard : CliquePeelGuard) (sound : CliqueGuardSound guard)
    (bs : CliqueBank) (k : Nat) (t : Int) (valid : cliqueBankValid bs=true) :
    Feasible (t,cliqueBankRows bs)↔Feasible
      (t-(cliqueBankFloor bs-cliqueBankFloor ((cliquePeelStepWith guard)^[k] bs)),
        cliqueBankRows ((cliquePeelStepWith guard)^[k] bs)) := by
  induction k generalizing bs t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have sub := clique_peel_step_with_sublist guard bs
    have exact' := (clique_peel_step_with_exact guard sound bs t valid).trans
      (ih (cliquePeelStepWith guard bs)
        (t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelStepWith guard bs)))
        (clique_bank_valid_sublist sub valid))
    have eq : t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelStepWith guard bs))-
        (cliqueBankFloor (cliquePeelStepWith guard bs)-
          cliqueBankFloor ((cliquePeelStepWith guard)^[k] (cliquePeelStepWith guard bs))) =
        t-(cliqueBankFloor bs-cliqueBankFloor ((cliquePeelStepWith guard)^[k] (cliquePeelStepWith guard bs))) := by omega
    rw [eq] at exact'
    exact exact'

theorem clique_peel_with_fixed (guard : CliquePeelGuard) (bs : CliqueBank) (k : Nat) (large : bs.length≤k) :
    cliquePeelStepWith guard ((cliquePeelStepWith guard)^[k] bs)=(cliquePeelStepWith guard)^[k] bs := by
  induction k generalizing bs with
  | zero =>
    rcases clique_peel_step_with_progress guard bs with eq|short
    · exact eq
    · omega
  | succ k ih =>
    rcases clique_peel_step_with_progress guard bs with eq|short
    · simpa only [Function.iterate_fixed eq] using eq
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem clique_peel_run_with_unpeelable (guard : CliquePeelGuard) (bs : CliqueBank) :
    ∀ b∈cliquePeelRunWith guard bs,guard b ((cliquePeelRunWith guard bs).erase b)=false := by
  let rs := cliquePeelRunWith guard bs
  have fixed : cliquePeelStepWith guard rs=rs := clique_peel_with_fixed guard bs bs.length le_rfl
  cases hit : cliquePeelChoiceWith guard rs with
  | none =>
    intro b mem
    exact Bool.eq_false_iff.mpr ((List.find?_eq_none.mp hit) b mem)
  | some b =>
    have mem := (clique_peel_choice_with_spec hit).1
    have short := List.length_erase_of_mem mem
    have eq : rs.erase b=rs := by simpa [cliquePeelStepWith,hit] using fixed
    rw [eq] at short
    have positive : 0<rs.length := List.length_pos_of_mem mem
    omega

def cliquePeeledDecisionWith (guard : CliquePeelGuard) (bs : CliqueBank) (t : Int) : Option Bool :=
  if !cliqueBankValid bs then none
  else
    let rs := cliquePeelRunWith guard bs
    cliqueBankDecision rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem clique_peeled_decision_with_exact {guard : CliquePeelGuard} (sound : CliqueGuardSound guard)
    {bs : CliqueBank} {t : Int} {out : Bool}
    (hit : cliquePeeledDecisionWith guard bs t=some out) : out=true↔Feasible (t,cliqueBankRows bs) := by
  by_cases valid : cliqueBankValid bs=true
  · have result : cliqueBankDecision (cliquePeelRunWith guard bs)
        (t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelRunWith guard bs)))=some out := by
      simpa [cliquePeeledDecisionWith,valid] using hit
    exact (clique_bank_decision_exact result).trans
      (clique_peel_iterate_with_exact guard sound bs bs.length t valid).symm
  · simp [cliquePeeledDecisionWith,valid] at hit

def aggregatePeeledDecideWith (guard : CliquePeelGuard) (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs then cliquePeeledDecisionWith guard bs r.1 else none

theorem aggregate_peeled_decide_with_exact {guard : CliquePeelGuard} (sound : CliqueGuardSound guard)
    {e : Energy} {out : Bool} (hit : aggregatePeeledDecideWith guard e=some out) : out=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases fit : cliqueBankCheck r bs=true
  · have found : cliquePeeledDecisionWith guard bs r.1=some out := by
      simpa [aggregatePeeledDecideWith,r,bs,fit] using hit
    exact (clique_peeled_decision_with_exact sound found).trans ((clique_bank_check_exact fit).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregatePeeledDecideWith,r,bs,fit] at hit

def sharpAggregateDecide : Energy→Option Bool := aggregatePeeledDecideWith cliqueSharpCanPeel

theorem sharp_aggregate_decide_exact {e : Energy} {out : Bool} (hit : sharpAggregateDecide e=some out) :
    out=true↔Feasible e :=
  aggregate_peeled_decide_with_exact clique_sharp_guard_sound hit

theorem sharp_aggregate_core_gap (bs : CliqueBank) :
    ∀ b∈cliquePeelRunWith cliqueSharpCanPeel bs,
      (cliquePrivate b ((cliquePeelRunWith cliqueSharpCanPeel bs).erase b)).length+2≤
        (cliqueShared b ((cliquePeelRunWith cliqueSharpCanPeel bs).erase b)).length := by
  intro b mem
  have no := clique_peel_run_with_unpeelable cliqueSharpCanPeel bs b mem
  simp [cliqueSharpCanPeel] at no
  omega

#print axioms clique_sharp_guard_sound
#print axioms clique_guard_peel_exact
#print axioms clique_peel_iterate_with_exact
#print axioms clique_peel_run_with_unpeelable
#print axioms sharp_aggregate_decide_exact
#print axioms sharp_aggregate_core_gap

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

