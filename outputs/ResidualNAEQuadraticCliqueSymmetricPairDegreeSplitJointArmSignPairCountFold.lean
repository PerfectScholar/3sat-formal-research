import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairCountBounds

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

abbrev SignPairPrepared := (Nat×Int)×Option (List SignHullSummary×List SignPairState)
abbrev SignPairCountContext := (Ramps×SpinConditions)×Nat

def signPairPrepareLayer (rs : Ramps) (d : Nat×Int) (tail : Charges) : SignPairPrepared :=
  (d,(signHullRun rs (tail.map Prod.snd)).bind fun old=>
    (signHullStep rs d.2 old).map fun next=>(old,signPairStates next))

def signPairPrepareLayers (rs : Ramps) : Charges→List SignPairPrepared
  | []=>[]
  | d::bs=>signPairPrepareLayer rs d bs::signPairPrepareLayers rs bs

def boundedSignPairCountStep (ctx : SignPairCountContext) (prev : Option SignPairCountTable)
    (stage : SignPairPrepared) : Option SignPairCountTable :=
  prev.bind fun old=>stage.2.bind fun layer=>
    let out := signPairCountStep ctx.1.1 layer.1 ctx.1.2 stage.1 layer.2 old
    if out.all (fun row=>decide (row.2≤ctx.2)) then some out else none

def boundedSignPairCountFold (p : SignPairCountContext×List SignPairPrepared) : Option SignPairCountTable :=
  p.2.foldr (fun stage st=>boundedSignPairCountStep p.1 st stage) (some signPairCountStart)

def computedSignPairCountRun (rs : Ramps) (cs : SpinConditions) (bs : Charges) : Option SignPairCountTable :=
  boundedSignPairCountFold (((rs,cs),4^bs.length),signPairPrepareLayers rs bs)

theorem sign_pair_count_value_bound {rs : Ramps} {cs : SpinConditions} {bs : Charges} {out : SignPairCountTable}
    (run : signPairCountRun rs cs bs=some out) {row : SignPairState×Nat} (mem : row∈out) :
    row.2≤4^bs.length :=
  (List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem (f:=Prod.snd) mem)).trans
    (sign_pair_count_run_mass run)

theorem bounded_sign_pair_count_fold_exact (rs : Ramps) (cs : SpinConditions) (bs : Charges) (limit : Nat)
    (bound : 4^bs.length≤limit) :
    boundedSignPairCountFold (((rs,cs),limit),signPairPrepareLayers rs bs)=signPairCountRun rs cs bs := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    have subBound : 4^bs.length≤limit := by
      change 4^(bs.length+1)≤limit at bound
      rw [pow_succ] at bound
      omega
    let ctx : SignPairCountContext := ((rs,cs),limit)
    change boundedSignPairCountStep ctx (boundedSignPairCountFold (ctx,signPairPrepareLayers rs bs))
      (signPairPrepareLayer rs d bs)=_
    rw [ih subBound]
    cases prev : signPairCountRun rs cs bs with
    | none => simp [boundedSignPairCountStep,signPairCountRun,prev]
    | some old =>
      cases geo : signHullRun rs (bs.map Prod.snd) with
      | none => simp [boundedSignPairCountStep,signPairPrepareLayer,signPairCountRun,prev,geo]
      | some h =>
        cases next : signHullStep rs d.2 h with
        | none => simp [boundedSignPairCountStep,signPairPrepareLayer,signPairCountRun,prev,geo,next]
        | some t =>
          let out := signPairCountStep rs h cs d (signPairStates t) old
          have hit : signPairCountRun rs cs (d::bs)=some out := by
            simp [signPairCountRun,geo,next,prev,out]
          have all : out.all (fun row=>decide (row.2≤limit))=true := by
            apply List.all_eq_true.mpr
            intro row mem
            exact decide_eq_true_eq.mpr ((sign_pair_count_value_bound hit mem).trans bound)
          simp only [boundedSignPairCountStep,signPairPrepareLayer,geo,next,Option.bind_some,Option.map_some,ctx,hit]
          change (if out.all (fun row=>decide (row.2≤limit)) then some out else none)=some out
          rw [ite_eq_left all]

theorem computed_sign_pair_count_run_exact (rs : Ramps) (cs : SpinConditions) (bs : Charges) :
    computedSignPairCountRun rs cs bs=signPairCountRun rs cs bs :=
  bounded_sign_pair_count_fold_exact rs cs bs _ le_rfl

#print axioms sign_pair_count_value_bound
#print axioms computed_sign_pair_count_run_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
