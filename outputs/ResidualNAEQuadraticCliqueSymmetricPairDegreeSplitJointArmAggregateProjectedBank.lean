import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateProjectedCost

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

abbrev CliqueProjectionBank := List CliqueProjection

def cliqueProjectBank (bs : CliqueBank) : CliqueProjectionBank :=
  bs.map fun b=>cliqueProjectFactor b (bs.erase b)

def cliqueProjectionBankScore (ps : CliqueProjectionBank) (a : Nat→Bool) : Int :=
  (ps.map fun p=>cliqueProjectedScore p a).sum

theorem clique_bank_names_of_factor {bs : CliqueBank} {b : CliqueFactor} {v : Nat}
    (mem : b∈bs) (inside : v∈b.1) : v∈cliqueBankNames bs :=
  List.mem_flatMap.mpr ⟨b,mem,inside⟩

theorem clique_private_mem_iff {b : CliqueFactor} {bs : CliqueBank} {v : Nat} :
    v∈cliquePrivate b bs ↔ v∈b.1 ∧ v∉cliqueBankNames bs := by simp [cliquePrivate]

theorem clique_shared_mem_iff {b : CliqueFactor} {bs : CliqueBank} {v : Nat} :
    v∈cliqueShared b bs ↔ v∈b.1 ∧ v∈cliqueBankNames bs := by simp [cliqueShared]

theorem clique_private_owner_unique {bs : CliqueBank} {b q : CliqueFactor} {v : Nat}
    (qm : q∈bs) (hb : v∈cliquePrivate b (bs.erase b))
    (hq : v∈cliquePrivate q (bs.erase q)) : b=q := by
  by_contra apart
  have qrest : q∈bs.erase b := (List.mem_erase_of_ne (Ne.symm apart)).mpr qm
  exact (clique_private_mem_iff.mp hb).2
    (clique_bank_names_of_factor qrest (clique_private_mem_iff.mp hq).1)

theorem clique_shared_not_private {bs : CliqueBank} {b q : CliqueFactor} {v : Nat}
    (bm : b∈bs) (qm : q∈bs) (hb : v∈cliqueShared b (bs.erase b)) :
    v∉cliquePrivate q (bs.erase q) := by
  intro hq
  by_cases same : b=q
  · subst q
    exact (clique_private_mem_iff.mp hq).2 (clique_shared_mem_iff.mp hb).2
  · have brest : b∈bs.erase q := (List.mem_erase_of_ne same).mpr bm
    exact (clique_private_mem_iff.mp hq).2
      (clique_bank_names_of_factor brest (clique_shared_mem_iff.mp hb).1)

private theorem clique_uniform_cost_on_names {b : CliqueFactor} {a c : Nat→Bool}
    (same : ∀ v∈b.1,c v=a v) :
    energyCost c (uniform b.1 b.2)=energyCost a (uniform b.1 b.2) := by
  have eq : tally c b.1=tally a b.1 := by
    unfold tally
    congr 1
    apply List.map_congr_left
    intro v hv
    simp [same v hv]
  have p := uniform_square c b.1 b.2
  have q := uniform_square a b.1 b.2
  rw [eq] at p
  linarith

private theorem clique_bank_valid_factor {bs : CliqueBank} (valid : cliqueBankValid bs=true)
    {b : CliqueFactor} (mem : b∈bs) : 0≤b.2 ∧ b.1.Nodup := by
  have bits := List.all_eq_true.mp valid b mem
  have both := Bool.and_eq_true_iff.mp bits
  refine ⟨of_decide_eq_true both.1,?_⟩
  rw [← beq_iff_eq.mp both.2]
  exact List.nodup_eraseDups _

theorem clique_bank_twice_cost (bs : CliqueBank) (a : Nat→Bool) :
    2*energyCost a (cliqueBankRows bs)=
      (bs.map fun b=>2*energyCost a (uniform b.1 b.2)).sum := by
  induction bs with
  | nil => simp [cliqueBankRows,energyCost]
  | cons b bs ih =>
    simp only [cliqueBankRows,List.flatMap_cons,energyCost,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at *
    linarith

private theorem clique_projected_score_sum (ps : CliqueProjectionBank) (a : Nat→Bool) :
    (cliqueProjectionBankScore ps a:ℚ)=(ps.map fun p=>(cliqueProjectedScore p a:ℚ)).sum := by
  induction ps with
  | nil => simp [cliqueProjectionBankScore]
  | cons p ps ih => simp [cliqueProjectionBankScore] at ih ⊢; rw [ih]

theorem clique_bank_project_lower (bs : CliqueBank) (valid : cliqueBankValid bs=true) (a c : Nat→Bool)
    (agree : ∀ b∈bs,∀ v∈cliqueShared b (bs.erase b),c v=a v) :
    (cliqueProjectionBankScore (cliqueProjectBank bs) a:ℚ)≤2*energyCost c (cliqueBankRows bs) := by
  rw [clique_projected_score_sum,clique_bank_twice_cost]
  simp only [cliqueProjectBank,List.map_map,Function.comp_def]
  exact List.sum_le_sum (fun b bm=>
    clique_private_project_lower b (bs.erase b) a c (clique_bank_valid_factor valid bm).1 (agree b bm))

theorem clique_bank_project_attained (bs : CliqueBank) (valid : cliqueBankValid bs=true) (a : Nat→Bool) :
    ∃ c : Nat→Bool,(∀ b∈bs,∀ v∈cliqueShared b (bs.erase b),c v=a v) ∧
      (cliqueProjectionBankScore (cliqueProjectBank bs) a:ℚ)=2*energyCost c (cliqueBankRows bs) := by
  classical
  let Member := {b : CliqueFactor // b∈bs}
  have existsLocal (b : Member) :
      ∃ w : Nat→Bool,(∀ v∈cliqueBankNames (bs.erase b.val),w v=a v) ∧
        (cliqueProjectedScore (cliqueProjectFactor b.val (bs.erase b.val)) a:ℚ)=
          2*energyCost w (uniform b.val.1 b.val.2) :=
    clique_private_project_attained b.val (bs.erase b.val) a (clique_bank_valid_factor valid b.property).2
  let pick (b : Member) : Nat→Bool := Classical.choose (existsLocal b)
  have pickSpec (b : Member) :
      (∀ v∈cliqueBankNames (bs.erase b.val),pick b v=a v) ∧
        (cliqueProjectedScore (cliqueProjectFactor b.val (bs.erase b.val)) a:ℚ)=
          2*energyCost (pick b) (uniform b.val.1 b.val.2) := Classical.choose_spec (existsLocal b)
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
      have same : (Classical.choose found).val=b.val :=
        clique_private_owner_unique b.property (Classical.choose_spec found) privateMem
      have sameSubtype : Classical.choose found=b := Subtype.ext same
      simp [c,found,sameSubtype]
  refine ⟨c,(fun b bm v hv=>exterior ⟨b,bm⟩ v hv),?_⟩
  rw [clique_projected_score_sum,clique_bank_twice_cost]
  simp only [cliqueProjectBank,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro b bm
  let entry : Member := ⟨b,bm⟩
  have score := (pickSpec entry).2
  have equal := clique_uniform_cost_on_names (b:=b) (a:=pick entry) (c:=c) (localAgree entry)
  rw [equal]
  exact score

theorem clique_bank_project_exact (bs : CliqueBank) (valid : cliqueBankValid bs=true) (t : Int) :
    Feasible (t,cliqueBankRows bs)↔
      ∃ a : Nat→Bool,cliqueProjectionBankScore (cliqueProjectBank bs) a≤2*t := by
  constructor
  · rintro ⟨a,paid⟩
    have lower := clique_bank_project_lower bs valid a a (fun _ _ _ _=>rfl)
    change energyCost a (cliqueBankRows bs)≤(t:ℚ) at paid
    refine ⟨a,?_⟩
    exact_mod_cast (show (cliqueProjectionBankScore (cliqueProjectBank bs) a:ℚ)≤2*(t:ℚ) by linarith)
  · rintro ⟨a,paid⟩
    obtain ⟨c,_,exactness⟩ := clique_bank_project_attained bs valid a
    have cast : (cliqueProjectionBankScore (cliqueProjectBank bs) a:ℚ)≤2*(t:ℚ) := by exact_mod_cast paid
    exact ⟨c,by change energyCost c (cliqueBankRows bs)≤(t:ℚ); linarith⟩

#print axioms clique_private_owner_unique
#print axioms clique_shared_not_private
#print axioms clique_bank_project_lower
#print axioms clique_bank_project_attained
#print axioms clique_bank_project_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

