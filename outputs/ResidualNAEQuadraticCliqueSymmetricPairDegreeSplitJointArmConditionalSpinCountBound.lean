import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalSpinCount

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem fiber_count_lookup_bound {tab : FiberCountTable} {limit : Nat}
    (bound : ∀ row∈tab,row.2≤limit) (q : Int) : fiberCountLookup tab q≤limit := by
  unfold fiberCountLookup
  cases h : tab.find? (fun e=>e.1==q) with
  | none => simp
  | some row => exact bound row (List.mem_of_find?_eq_some h)

theorem count_branch_bound (cs : SpinConditions) (d : Nat×Int) (v : Int) {count limit : Nat}
    (bound : count≤limit) : countBranch cs d v count≤limit := by
  unfold countBranch
  split
  · exact bound
  · omega

theorem fiber_count_run_bound (keys : List Int) (cs : SpinConditions) (bs : Charges) :
    ∀ row∈fiberCountRun keys cs bs,row.2≤3^bs.length := by
  induction bs with
  | nil =>
    intro row mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    change (if q=0 then 1 else 0)≤1
    split <;> decide
  | cons d bs ih =>
    intro row mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    have a := count_branch_bound cs d 0 (fiber_count_lookup_bound ih q)
    have b := count_branch_bound cs d 1 (fiber_count_lookup_bound ih (q-d.2))
    have c := count_branch_bound cs d (-1) (fiber_count_lookup_bound ih (q+d.2))
    change countBranch cs d 0 (fiberCountLookup (fiberCountRun keys cs bs) q)+
      countBranch cs d 1 (fiberCountLookup (fiberCountRun keys cs bs) (q-d.2))+
      countBranch cs d (-1) (fiberCountLookup (fiberCountRun keys cs bs) (q+d.2))≤3^(bs.length+1)
    rw [pow_succ]
    omega

abbrev FiberCountBudget := (List Int×SpinConditions)×Nat

def boundedFiberCountStep (ctx : FiberCountBudget) (st : Option FiberCountTable) (d : Nat×Int) :
    Option FiberCountTable :=
  st.bind fun table=>
    let out := fiberCountUpdate ctx.1.1 ctx.1.2 d table
    if out.all (fun row=>decide (row.2≤ctx.2)) then some out else none

def boundedFiberCountRun (p : FiberCountBudget×Charges) : Option FiberCountTable :=
  p.2.foldr (fun d st=>boundedFiberCountStep p.1 st d) (some (fiberCountStart p.1.1.1))

theorem bounded_fiber_count_run_exact (keys : List Int) (cs : SpinConditions) (bs : Charges) (limit : Nat)
    (bound : 3^bs.length≤limit) :
    boundedFiberCountRun (((keys,cs),limit),bs)=some (fiberCountRun keys cs bs) := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    have sub : 3^bs.length≤limit := by
      change 3^(bs.length+1)≤limit at bound
      rw [pow_succ] at bound
      omega
    have tail := ih sub
    unfold boundedFiberCountRun at tail ⊢
    rw [List.foldr_cons,tail]
    have all : (fiberCountRun keys cs (d::bs)).all (fun row=>decide (row.2≤limit))=true := by
      apply List.all_eq_true.mpr
      intro row mem
      exact decide_eq_true_eq.mpr ((fiber_count_run_bound keys cs (d::bs) row mem).trans bound)
    change (fiberCountUpdate keys cs d (fiberCountRun keys cs bs)).all (fun row=>decide (row.2≤limit))=true at all
    simp [boundedFiberCountStep,all,fiberCountRun]

def computedFiberCount (keys : List Int) (cs : SpinConditions) (bs : Charges) (q : Int) : Nat :=
  ((boundedFiberCountRun (((keys,cs),3^bs.length),bs)).map (fun table=>fiberCountLookup table q)).getD 0

theorem computed_fiber_count_correct (keys : List Int) (cs : SpinConditions) (bs : Charges) (q : Int) :
    computedFiberCount keys cs bs q=fiberCountLookup (fiberCountRun keys cs bs) q := by
  simp [computedFiberCount,bounded_fiber_count_run_exact keys cs bs (3^bs.length) le_rfl]

theorem computed_fiber_count_exact {keys : List Int} {cs : SpinConditions} {bs : Charges} {q : Int}
    (unique : (bs.map Prod.fst).Nodup) (cover : ∀ k∈fieldValues (bs.map Prod.snd),k∈keys) :
    computedFiberCount keys cs bs q=exactFiberCount bs cs q := by
  rw [computed_fiber_count_correct,fiber_count_run_exact keys cs bs unique cover]

#print axioms fiber_count_run_bound
#print axioms bounded_fiber_count_run_exact
#print axioms computed_fiber_count_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
