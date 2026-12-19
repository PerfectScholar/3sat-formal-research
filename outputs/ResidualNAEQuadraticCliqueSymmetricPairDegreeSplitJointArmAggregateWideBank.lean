import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWideFactor

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem clique_bank_glue_private (bs : CliqueBank) (a : Nat→Bool)
    (property : CliqueFactor→(Nat→Bool)→Prop)
    (witness : ∀ b∈bs,∃ c : Nat→Bool,(∀ v∈cliqueBankNames (bs.erase b),c v=a v) ∧ property b c)
    (congruent : ∀ b∈bs,∀ c d : Nat→Bool,(∀ v∈b.1,d v=c v) → property b c → property b d) :
    ∃ c : Nat→Bool,(∀ b∈bs,∀ v∈cliqueShared b (bs.erase b),c v=a v) ∧ ∀ b∈bs,property b c := by
  classical
  let Member := {b : CliqueFactor // b∈bs}
  let pick (b : Member) : Nat→Bool := Classical.choose (witness b.val b.property)
  have pickSpec (b : Member) :
      (∀ v∈cliqueBankNames (bs.erase b.val),pick b v=a v) ∧ property b.val (pick b) :=
    Classical.choose_spec (witness b.val b.property)
  let c : Nat→Bool := fun v=>
    if h : ∃ b : Member,v∈cliquePrivate b.val (bs.erase b.val)
    then pick (Classical.choose h) v
    else a v
  have exterior (b : Member) (v : Nat) (hv : v∈cliqueShared b.val (bs.erase b.val)) : c v=a v := by
    have none : ¬∃ q : Member,v∈cliquePrivate q.val (bs.erase q.val) := by
      rintro ⟨q,hq⟩
      exact clique_shared_not_private b.property q.property hv hq
    simp [c,none]
  have localAgree (b : Member) : ∀ v∈b.val.1,c v=pick b v := by
    intro v hv
    by_cases shared : v∈cliqueBankNames (bs.erase b.val)
    · exact (exterior b v (clique_shared_mem_iff.mpr ⟨hv,shared⟩)).trans ((pickSpec b).1 v shared).symm
    · have privateMem := clique_private_mem_iff.mpr ⟨hv,shared⟩
      have found : ∃ q : Member,v∈cliquePrivate q.val (bs.erase q.val) := ⟨b,privateMem⟩
      have equal : (Classical.choose found).val=b.val :=
        clique_private_owner_unique b.property (Classical.choose_spec found) privateMem
      have sameSubtype : Classical.choose found=b := Subtype.ext equal
      simp [c,found,sameSubtype]
  refine ⟨c,(fun b bm v hv=>exterior ⟨b,bm⟩ v hv),?_⟩
  intro b bm
  let entry : Member := ⟨b,bm⟩
  exact congruent b bm (pick entry) c (localAgree entry) (pickSpec entry).2

def cliqueWideBankCanCompile (bs : CliqueBank) : Bool :=
  bs.all (fun b=>cliqueWideCanCompile b (bs.erase b))

def cliqueWideBankRows (bs : CliqueBank) : List Coupling :=
  bs.flatMap (fun b=>cliqueWideRows b (bs.erase b))

def cliqueWideBankShift (bs : CliqueBank) : Int :=
  (bs.map (fun b=>cliqueWideShift b (bs.erase b))).sum

private theorem clique_wide_bank_valid_factor {bs : CliqueBank} (valid : cliqueBankValid bs=true)
    {b : CliqueFactor} (mem : b∈bs) : 0≤b.2 ∧ b.1.Nodup := by
  have bits := List.all_eq_true.mp valid b mem
  have both := Bool.and_eq_true_iff.mp bits
  refine ⟨of_decide_eq_true both.1,?_⟩
  rw [← beq_iff_eq.mp both.2]
  exact List.nodup_eraseDups _

private theorem clique_wide_cast_sum {α : Type} (xs : List α) (f : α→Int) :
    ((xs.map f).sum:ℚ)=(xs.map (fun x=>(f x:ℚ))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem clique_wide_cost_sum {α : Type} (xs : List α) (rows : α→List Coupling) (a : Nat→Bool) :
    energyCost a (xs.flatMap rows)=(xs.map (fun x=>energyCost a (rows x))).sum := by
  induction xs with
  | nil => simp [energyCost]
  | cons x xs ih =>
    simp only [List.flatMap_cons,energyCost,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    rw [ih]

private theorem clique_wide_bank_shifted_sum (bs : CliqueBank) (a : Nat→Bool) :
    energyCost a (cliqueWideBankRows bs)-(cliqueWideBankShift bs:ℚ)=
      (bs.map (fun b=>energyCost a (cliqueWideRows b (bs.erase b))-(cliqueWideShift b (bs.erase b):ℚ))).sum := by
  unfold cliqueWideBankRows cliqueWideBankShift
  rw [clique_wide_cost_sum,clique_wide_cast_sum]
  have eq (xs : CliqueBank) :
      (xs.map fun b=>energyCost a (cliqueWideRows b (bs.erase b))).sum-
        (xs.map fun b=>(cliqueWideShift b (bs.erase b):ℚ)).sum =
      (xs.map fun b=>energyCost a (cliqueWideRows b (bs.erase b))-(cliqueWideShift b (bs.erase b):ℚ)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      linarith
  exact eq bs

theorem clique_wide_bank_lower (bs : CliqueBank) (a : Nat→Bool)
    (valid : cliqueBankValid bs=true) (ok : cliqueWideBankCanCompile bs=true) :
    (cliqueProjectionBankScore (cliqueProjectBank bs) a:ℚ)≤
      energyCost a (cliqueWideBankRows bs)-(cliqueWideBankShift bs:ℚ) := by
  rw [clique_wide_bank_shifted_sum]
  unfold cliqueProjectionBankScore
  rw [clique_wide_cast_sum]
  simp only [cliqueProjectBank,List.map_map,Function.comp_def]
  apply List.sum_le_sum
  intro b mem
  obtain ⟨nn,nd⟩ := clique_wide_bank_valid_factor valid mem
  exact clique_wide_factor_lower b (bs.erase b) a nd nn (List.all_eq_true.mp ok b mem)

theorem clique_wide_bank_attained (bs : CliqueBank) (a : Nat→Bool)
    (valid : cliqueBankValid bs=true) (ok : cliqueWideBankCanCompile bs=true) :
    ∃ c : Nat→Bool,(cliqueProjectionBankScore (cliqueProjectBank bs) a:ℚ)=
      energyCost c (cliqueWideBankRows bs)-(cliqueWideBankShift bs:ℚ) := by
  let property (b : CliqueFactor) (c : Nat→Bool) :=
    (cliqueProjectedScore (cliqueProjectFactor b (bs.erase b)) a:ℚ)=
      energyCost c (cliqueWideRows b (bs.erase b))-(cliqueWideShift b (bs.erase b):ℚ)
  have witness : ∀ b∈bs,∃ c : Nat→Bool,(∀ v∈cliqueBankNames (bs.erase b),c v=a v) ∧ property b c := by
    intro b bm
    exact clique_wide_factor_attained b (bs.erase b) a
      (clique_wide_bank_valid_factor valid bm).2 (List.all_eq_true.mp ok b bm)
  have congruent : ∀ b∈bs,∀ c d : Nat→Bool,(∀ v∈b.1,d v=c v) → property b c → property b d := by
    intro b bm c d agree read
    have same := clique_wide_factor_congr b (bs.erase b) c d (clique_wide_bank_valid_factor valid bm).2
      (List.all_eq_true.mp ok b bm) agree
    unfold property at read ⊢
    rw [same]
    exact read
  obtain ⟨c,_,all⟩ := clique_bank_glue_private bs a property witness congruent
  refine ⟨c,?_⟩
  rw [clique_wide_bank_shifted_sum]
  unfold cliqueProjectionBankScore
  rw [clique_wide_cast_sum]
  simp only [cliqueProjectBank,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro b bm
  exact all b bm

def cliqueWideBankEnergy (bs : CliqueBank) (t : Int) : Option Energy :=
  if cliqueWideBankCanCompile bs then some (2*t+cliqueWideBankShift bs,cliqueWideBankRows bs) else none

theorem clique_wide_bank_energy_exact {bs : CliqueBank} {t : Int} {r : Energy}
    (valid : cliqueBankValid bs=true) (hit : cliqueWideBankEnergy bs t=some r) :
    Feasible r↔Feasible (t,cliqueBankRows bs) := by
  by_cases ok : cliqueWideBankCanCompile bs=true
  · have eq : (2*t+cliqueWideBankShift bs,cliqueWideBankRows bs)=r := by
      simpa [cliqueWideBankEnergy,ok] using hit
    subst r
    rw [clique_bank_project_exact bs valid t]
    constructor
    · rintro ⟨a,paid⟩
      have lower := clique_wide_bank_lower bs a valid ok
      change energyCost a (cliqueWideBankRows bs)≤((2*t+cliqueWideBankShift bs:Int):ℚ) at paid
      push_cast at paid
      refine ⟨a,?_⟩
      exact_mod_cast (show (cliqueProjectionBankScore (cliqueProjectBank bs) a:ℚ)≤2*(t:ℚ) by linarith)
    · rintro ⟨a,paid⟩
      obtain ⟨c,read⟩ := clique_wide_bank_attained bs a valid ok
      have cast : (cliqueProjectionBankScore (cliqueProjectBank bs) a:ℚ)≤2*(t:ℚ) := by exact_mod_cast paid
      refine ⟨c,?_⟩
      change energyCost c (cliqueWideBankRows bs)≤((2*t+cliqueWideBankShift bs:Int):ℚ)
      push_cast
      linarith
  · simp [cliqueWideBankEnergy,ok] at hit

def aggregateWideBankReduce (bs : CliqueBank) (t : Int) : Option Energy :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueWideBankEnergy rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_wide_bank_reduce_exact {bs : CliqueBank} {t : Int} {r : Energy}
    (valid : cliqueBankValid bs=true) (hit : aggregateWideBankReduce bs t=some r) :
    Feasible r↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have sub : rs.Sublist bs := clique_peel_iterate_with_sublist _ _ _
  have reply : cliqueWideBankEnergy rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some r := hit
  exact (clique_wide_bank_energy_exact (clique_bank_valid_sublist sub valid) reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateWideReduce (e : Energy) : Option Energy :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then
    (aggregateWideBankReduce bs r.1).filter fun q=>decide (q.2.length<r.2.length)
  else none

theorem aggregate_wide_reduce_exact {e r : Energy} (hit : aggregateWideReduce e=some r) :
    Feasible r↔Feasible e := by
  let q := Budget.normalize e
  let bs := discoverCliqueBank q.2
  by_cases ok : (cliqueBankCheck q bs && cliqueBankValid bs)=true
  · have bits := Bool.and_eq_true_iff.mp ok
    have reply : (aggregateWideBankReduce bs q.1).filter (fun v=>decide (v.2.length<q.2.length))=some r := by
      simpa [aggregateWideReduce,q,bs,ok] using hit
    have raw := (Option.filter_eq_some_iff.mp reply).1
    exact (aggregate_wide_bank_reduce_exact bits.2 raw).trans ((clique_bank_check_exact bits.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateWideReduce,q,bs,ok] at hit

def wideAggregateDecide (e : Energy) : Option Bool :=
  (aggregateWideReduce e).bind projectedUnifiedDecide

theorem wide_aggregate_decide_exact {e : Energy} {b : Bool} (hit : wideAggregateDecide e=some b) :
    b=true↔Feasible e := by
  cases h : aggregateWideReduce e with
  | none => simp [wideAggregateDecide,h] at hit
  | some r =>
    have reply : projectedUnifiedDecide r=some b := by simpa [wideAggregateDecide,h] using hit
    exact (projected_unified_decide_exact reply).trans (aggregate_wide_reduce_exact h)

#print axioms clique_bank_glue_private
#print axioms clique_wide_bank_lower
#print axioms clique_wide_bank_attained
#print axioms clique_wide_bank_energy_exact
#print axioms aggregate_wide_bank_reduce_exact
#print axioms aggregate_wide_reduce_exact
#print axioms wide_aggregate_decide_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

