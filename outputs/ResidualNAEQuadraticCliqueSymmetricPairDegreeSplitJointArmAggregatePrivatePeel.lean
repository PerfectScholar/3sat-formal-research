import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateCliqueBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def cliqueBankNames (bs : CliqueBank) : List Nat := bs.flatMap Prod.fst

def cliqueShared (b : CliqueFactor) (bs : CliqueBank) : List Nat :=
  b.1.filter (cliqueBankNames bs).contains

def cliquePrivate (b : CliqueFactor) (bs : CliqueBank) : List Nat :=
  b.1.filter fun v=> !(cliqueBankNames bs).contains v

def cliqueCanPeel (b : CliqueFactor) (bs : CliqueBank) : Bool :=
  decide ((cliqueShared b bs).length≤(cliquePrivate b bs).length)

theorem clique_factor_floor_of_count (b : CliqueFactor) (a : Nat→Bool)
    (count : b.1.countP a=b.1.length/2) :
    energyCost a (uniform b.1 b.2)=(cliqueFactorFloor b:ℚ) := by
  have tallyEq : tally a b.1= -((b.1.length%2:Nat):ℚ) := by
    rw [tally_count,count]
    have intEq : (2:Int)*((b.1.length/2:Nat):Int)-(b.1.length:Int)= -((b.1.length%2:Nat):Int) := by omega
    exact_mod_cast intEq
  have values : b.1.length%2=0∨b.1.length%2=1 := by omega
  have square := uniform_square a b.1 b.2
  rw [tallyEq] at square
  have paritySquare : (-((b.1.length%2:Nat):ℚ))^2=((b.1.length%2:Nat):ℚ) := by
    rcases values with h|h <;> norm_num [h]
  rw [paritySquare] at square
  have intEq : (2:Int)*((b.1.length/2:Nat):Int)=(b.1.length:Int)-((b.1.length%2:Nat):Int) := by omega
  have countEq : (2:ℚ)*(b.1.length/2:Nat)=(b.1.length:ℚ)-(b.1.length%2:Nat) := by
    have cast := congrArg (fun z : Int=>(z:ℚ)) intEq
    push_cast at cast
    exact cast
  simp only [cliqueFactorFloor,minimum,Int.cast_neg,Int.cast_mul,Int.cast_natCast]
  linear_combination square/2 + (b.2:ℚ)*countEq/2

theorem clique_private_floor_extension (b : CliqueFactor) (bs : CliqueBank) (a : Nat→Bool)
    (nd : b.1.Nodup) (safe : cliqueCanPeel b bs=true) :
    ∃ c : Nat→Bool,(∀ v∈cliqueBankNames bs,c v=a v) ∧
      energyCost c (uniform b.1 b.2)=(cliqueFactorFloor b:ℚ) := by
  let shared := cliqueShared b bs
  let hidden := cliquePrivate b bs
  have perm : (shared++hidden).Perm b.1 := List.filter_append_perm _ _
  have len : shared.length+hidden.length=b.1.length := by simpa using perm.length_eq
  have small : shared.length≤hidden.length := of_decide_eq_true safe
  have halfShared : shared.length≤b.1.length/2 := by omega
  have halfPrivate : b.1.length/2≤hidden.length := by omega
  let need := b.1.length/2-shared.countP a
  have sharedCount := List.countP_le_length (l:=shared) (p:=a)
  have room : need≤hidden.length := Nat.sub_le .. |>.trans halfPrivate
  let chosen := hidden.take need
  let c : Nat→Bool := fun v=>if (cliqueBankNames bs).contains v then a v else chosen.contains v
  have agree : ∀ v∈cliqueBankNames bs,c v=a v := by
    intro v hv
    simp [c,hv]
  have cs : shared.countP c=shared.countP a := by
    apply List.countP_congr
    intro v hv
    rw [agree v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)]
  have cp : hidden.countP c=hidden.countP chosen.contains := by
    apply List.countP_congr
    intro v hv
    have no := (List.mem_filter.mp hv).2
    have off : (cliqueBankNames bs).contains v=false := by simpa using no
    unfold c
    rw [off]
    simp
  have hiddenCount : hidden.countP chosen.contains=need := by
    rw [List.countP_eq_length_filter]
    exact TwoClasses.take_count hidden (nd.filter _) room
  have total : b.1.countP c=b.1.length/2 := by
    have same : (shared++hidden).countP c=b.1.countP c := by
      simp only [List.countP_eq_length_filter]
      exact (perm.filter c).length_eq
    rw [List.countP_append,cs,cp,hiddenCount] at same
    dsimp [need] at same
    omega
  exact ⟨c,agree,clique_factor_floor_of_count b c total⟩

theorem clique_bank_cost_congr (bs : CliqueBank) (a c : Nat→Bool)
    (agree : ∀ v∈cliqueBankNames bs,c v=a v) :
    energyCost c (cliqueBankRows bs)=energyCost a (cliqueBankRows bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have same : tally c b.1=tally a b.1 := by
      unfold tally
      congr 1
      apply List.map_congr_left
      intro v hv
      simp [agree v (by simp [cliqueBankNames,hv])]
    have first := uniform_square c b.1 b.2
    have second := uniform_square a b.1 b.2
    rw [same] at first
    have localEq : energyCost c (uniform b.1 b.2)=energyCost a (uniform b.1 b.2) := by linarith
    have tailEq := ih (fun v hv=>agree v (by
      change v∈b.1++cliqueBankNames bs
      exact List.mem_append.mpr (.inr hv)))
    simp only [cliqueBankRows,List.flatMap_cons,energyCost,List.map_append,List.sum_append] at *
    rw [localEq,tailEq]

theorem clique_bank_valid_sublist {bs rs : CliqueBank} (sub : rs.Sublist bs)
    (valid : cliqueBankValid bs=true) : cliqueBankValid rs=true := by
  apply List.all_eq_true.mpr
  intro b hb
  exact List.all_eq_true.mp valid b (sub.subset hb)

theorem clique_private_peel_exact (b : CliqueFactor) (bs : CliqueBank) (t : Int)
    (valid : cliqueBankValid (b::bs)=true) (safe : cliqueCanPeel b bs=true) :
    Feasible (t,cliqueBankRows (b::bs))↔Feasible (t-cliqueFactorFloor b,cliqueBankRows bs) := by
  have head : cliqueBankValid [b]=true := List.all_eq_true.mpr (fun c hc=>
    List.all_eq_true.mp valid c (by simp_all))
  have bits : (decide (0≤b.2) && (b.1.eraseDups==b.1))=true := by
    simpa [cliqueBankValid] using head
  have nd : b.1.Nodup := by
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp bits).2
    rw [← eq]
    exact List.nodup_eraseDups _
  constructor
  · rintro ⟨a,paid⟩
    have floor : (cliqueFactorFloor b:ℚ)≤energyCost a (uniform b.1 b.2) := by
      simpa [cliqueBankRows,cliqueBankFloor,energyCost] using clique_bank_floor [b] head a
    change energyCost a (cliqueBankRows (b::bs))≤(t:ℚ) at paid
    have sumCost : energyCost a (cliqueBankRows (b::bs))=
        energyCost a (uniform b.1 b.2)+energyCost a (cliqueBankRows bs) := by
      simp only [cliqueBankRows,List.flatMap_cons,energyCost,List.map_append,List.sum_append]
    rw [sumCost] at paid
    refine ⟨a,?_⟩
    change energyCost a (cliqueBankRows bs)≤((t-cliqueFactorFloor b:Int):ℚ)
    rw [Int.cast_sub]
    linarith
  · rintro ⟨a,paid⟩
    obtain ⟨c,agree,floor⟩ := clique_private_floor_extension b bs a nd safe
    have same := clique_bank_cost_congr bs a c agree
    change energyCost a (cliqueBankRows bs)≤((t-cliqueFactorFloor b:Int):ℚ) at paid
    rw [Int.cast_sub] at paid
    refine ⟨c,?_⟩
    change energyCost c (cliqueBankRows (b::bs))≤(t:ℚ)
    simp only [cliqueBankRows,List.flatMap_cons,energyCost,List.map_append,List.sum_append] at *
    linarith

def cliquePeelChoice (bs : CliqueBank) : Option CliqueFactor :=
  bs.find? fun b=>cliqueCanPeel b (bs.erase b)

def cliquePeelStep (bs : CliqueBank) : CliqueBank :=
  (cliquePeelChoice bs).elim bs (fun b=>bs.erase b)

theorem clique_peel_choice_spec {bs : CliqueBank} {b : CliqueFactor} (hit : cliquePeelChoice bs=some b) :
    b∈bs ∧ cliqueCanPeel b (bs.erase b)=true := by
  unfold cliquePeelChoice at hit
  exact ⟨List.mem_of_find?_eq_some hit,List.find?_some (p:=fun x=>cliqueCanPeel x (bs.erase x)) hit⟩

theorem clique_peel_step_sublist (bs : CliqueBank) : (cliquePeelStep bs).Sublist bs := by
  cases hit : cliquePeelChoice bs <;> simp [cliquePeelStep,hit,List.erase_sublist]

theorem clique_peel_step_progress (bs : CliqueBank) :
    cliquePeelStep bs=bs∨(cliquePeelStep bs).length<bs.length := by
  cases hit : cliquePeelChoice bs with
  | none => exact Or.inl (by simp [cliquePeelStep,hit])
  | some b =>
    have mem := (clique_peel_choice_spec hit).1
    right
    simp only [cliquePeelStep,hit,Option.elim_some,List.length_erase_of_mem mem]
    have positive : 0<bs.length := List.length_pos_of_mem mem
    omega

theorem clique_peel_step_exact (bs : CliqueBank) (t : Int) (valid : cliqueBankValid bs=true) :
    Feasible (t,cliqueBankRows bs)↔Feasible
      (t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelStep bs)),cliqueBankRows (cliquePeelStep bs)) := by
  cases hit : cliquePeelChoice bs with
  | none => simp [cliquePeelStep,hit]
  | some b =>
    obtain ⟨mem,safe⟩ := clique_peel_choice_spec hit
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
    have step : cliquePeelStep bs=rs := by simp [cliquePeelStep,hit,rs]
    rw [step,eq]
    exact (exists_congr (fun a=>by rw [cost])).trans (clique_private_peel_exact b rs t valid' safe)

def cliquePeelRun (bs : CliqueBank) : CliqueBank := cliquePeelStep^[bs.length] bs

theorem clique_peel_iterate_sublist (bs : CliqueBank) (k : Nat) :
    (cliquePeelStep^[k] bs).Sublist bs := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih => rw [Function.iterate_succ_apply']; exact (clique_peel_step_sublist _).trans ih

theorem clique_peel_iterate_exact (bs : CliqueBank) (k : Nat) (t : Int) (valid : cliqueBankValid bs=true) :
    Feasible (t,cliqueBankRows bs)↔Feasible
      (t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelStep^[k] bs)),cliqueBankRows (cliquePeelStep^[k] bs)) := by
  induction k generalizing bs t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have sub := clique_peel_step_sublist bs
    have exact' := (clique_peel_step_exact bs t valid).trans
      (ih (cliquePeelStep bs) (t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelStep bs)))
        (clique_bank_valid_sublist sub valid))
    have eq : t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelStep bs))-
        (cliqueBankFloor (cliquePeelStep bs)-cliqueBankFloor (cliquePeelStep^[k] (cliquePeelStep bs))) =
        t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelStep^[k] (cliquePeelStep bs))) := by omega
    rw [eq] at exact'
    exact exact'

theorem clique_peel_fixed (bs : CliqueBank) (k : Nat) (large : bs.length≤k) :
    cliquePeelStep (cliquePeelStep^[k] bs)=cliquePeelStep^[k] bs := by
  induction k generalizing bs with
  | zero =>
    rcases clique_peel_step_progress bs with eq|short
    · exact eq
    · omega
  | succ k ih =>
    rcases clique_peel_step_progress bs with eq|short
    · simpa only [Function.iterate_fixed eq] using eq
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem clique_peel_run_fixed (bs : CliqueBank) : cliquePeelStep (cliquePeelRun bs)=cliquePeelRun bs :=
  clique_peel_fixed _ _ le_rfl

theorem clique_peel_run_unpeelable (bs : CliqueBank) :
    ∀ b∈cliquePeelRun bs,cliqueCanPeel b ((cliquePeelRun bs).erase b)=false := by
  let rs := cliquePeelRun bs
  have fixed : cliquePeelStep rs=rs := clique_peel_run_fixed bs
  cases hit : cliquePeelChoice rs with
  | none =>
    intro b mem
    have off := (List.find?_eq_none.mp hit) b mem
    exact Bool.eq_false_iff.mpr off
  | some b =>
    have mem := (clique_peel_choice_spec hit).1
    have short := List.length_erase_of_mem mem
    have eq : rs.erase b=rs := by simpa [cliquePeelStep,hit] using fixed
    rw [eq] at short
    have positive : 0<rs.length := List.length_pos_of_mem mem
    omega

def cliquePeeledDecision (bs : CliqueBank) (t : Int) : Option Bool :=
  if !cliqueBankValid bs then none
  else
    let rs := cliquePeelRun bs
    cliqueBankDecision rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem clique_peeled_decision_exact {bs : CliqueBank} {t : Int} {out : Bool}
    (hit : cliquePeeledDecision bs t=some out) : out=true↔Feasible (t,cliqueBankRows bs) := by
  by_cases valid : cliqueBankValid bs=true
  · have result : cliqueBankDecision (cliquePeelRun bs)
        (t-(cliqueBankFloor bs-cliqueBankFloor (cliquePeelRun bs)))=some out := by
      simpa [cliquePeeledDecision,valid] using hit
    exact (clique_bank_decision_exact result).trans (clique_peel_iterate_exact bs bs.length t valid).symm
  · simp [cliquePeeledDecision,valid] at hit

def aggregatePeeledDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs then cliquePeeledDecision bs r.1 else none

theorem aggregate_peeled_decide_exact {e : Energy} {out : Bool} (hit : aggregatePeeledDecide e=some out) :
    out=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases fit : cliqueBankCheck r bs=true
  · have found : cliquePeeledDecision bs r.1=some out := by simpa [aggregatePeeledDecide,r,bs,fit] using hit
    exact (clique_peeled_decision_exact found).trans ((clique_bank_check_exact fit).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregatePeeledDecide,r,bs,fit] at hit

theorem clique_peeled_empty_complete {bs : CliqueBank} (valid : cliqueBankValid bs=true)
    (empty : cliquePeelRun bs=[]) (t : Int) :
    cliquePeeledDecision bs t=some (decide (cliqueBankFloor bs≤t)) := by
  have fits : XORSAT.solve (equations (cliqueBankPins []))=true := by decide +kernel
  have result := clique_bank_decision_complete_of_pairs (bs:=[]) (by rfl) fits (t-cliqueBankFloor bs)
  have zero : cliqueBankFloor []=0 := rfl
  have base : cliquePeeledDecision bs t=cliqueBankDecision [] (t-cliqueBankFloor bs) := by
    simp [cliquePeeledDecision,valid,empty,zero]
  rw [base,result]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [zero,decide_eq_true_eq]
  omega

#print axioms clique_private_floor_extension
#print axioms clique_private_peel_exact
#print axioms clique_peel_run_fixed
#print axioms clique_peel_run_unpeelable
#print axioms clique_peel_iterate_exact
#print axioms clique_peeled_empty_complete
#print axioms aggregate_peeled_decide_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

