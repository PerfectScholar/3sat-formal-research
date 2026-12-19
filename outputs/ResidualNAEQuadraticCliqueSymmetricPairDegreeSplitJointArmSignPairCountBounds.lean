import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairCountDP

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 2000000

private theorem nat_sum_map_swap {α β : Type} (xs : List α) (ys : List β) (f : α→β→Nat) :
    (xs.map fun x=>(ys.map fun y=>f x y).sum).sum=
      (ys.map fun y=>(xs.map fun x=>f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [List.sum_map_add,ih]

private theorem unique_route_mass {α : Type} [BEq α] [LawfulBEq α] (states : List α)
    (nd : states.Nodup) (target : Option α) (mass : Nat) :
    (states.map fun k=>if target==some k then mass else 0).sum≤mass := by
  induction states with
  | nil => simp
  | cons k states ih =>
    obtain ⟨away,nd'⟩ := List.nodup_cons.mp nd
    by_cases hit : target=some k
    · subst target
      have zero : (states.map fun a=>if some k==some a then mass else 0).sum=0 := by
        have eq : (states.map fun a=>if some k==some a then mass else 0)=states.map (fun _=>0) := by
          apply List.map_congr_left
          intro a am
          have ne : k≠a := by
            intro eq
            exact away (eq.symm ▸ am)
          simp [ne]
        rw [eq,List.sum_map_zero]
      rw [List.map_cons,List.sum_cons,zero]
      simp
    · simpa [hit] using ih nd'

theorem sign_pair_branch_mass (rs : Ramps) (hs : List SignHullSummary) (cs : SpinConditions)
    (d : Nat×Int) (b : Int×Int) (prev : SignPairCountTable) (out : List SignPairState)
    (nd : out.Nodup) :
    (out.map (signPairBranchCount rs hs cs d b prev)).sum≤(prev.map Prod.snd).sum := by
  unfold signPairBranchCount
  rw [nat_sum_map_swap]
  exact List.sum_le_sum (fun row _=>unique_route_mass out nd
    (signPairBranchKey rs hs cs d b (some row.1)) row.2)

theorem sign_pair_step_mass (rs : Ramps) (hs : List SignHullSummary) (cs : SpinConditions)
    (d : Nat×Int) (out : List SignPairState) (prev : SignPairCountTable) (nd : out.Nodup) :
    ((signPairCountStep rs hs cs d out prev).map Prod.snd).sum≤4*(prev.map Prod.snd).sum := by
  unfold signPairCountStep
  rw [List.map_map]
  change (out.map fun k=>(signPairBranches.map fun b=>signPairBranchCount rs hs cs d b prev k).sum).sum≤_
  rw [nat_sum_map_swap]
  have le : (signPairBranches.map fun b=>(out.map (signPairBranchCount rs hs cs d b prev)).sum).sum≤
      (signPairBranches.map fun _=>(prev.map Prod.snd).sum).sum :=
    List.sum_le_sum (fun b _=>sign_pair_branch_mass rs hs cs d b prev out nd)
  have right : (signPairBranches.map fun _=>(prev.map Prod.snd).sum).sum=4*(prev.map Prod.snd).sum := by
    simp [signPairBranches]
    omega
  exact le.trans_eq right

theorem sign_pair_count_run_mass {rs : Ramps} {cs : SpinConditions} {bs : Charges} {out : SignPairCountTable}
    (run : signPairCountRun rs cs bs=some out) : (out.map Prod.snd).sum≤4^bs.length := by
  induction bs generalizing out with
  | nil =>
    have eq : out=signPairCountStart := (Option.some.inj run).symm
    subst out
    simp [signPairCountStart]
  | cons d bs ih =>
    cases geom : signHullRun rs (bs.map Prod.snd) with
    | none => simp [signPairCountRun,geom] at run
    | some hs =>
      cases step : signHullStep rs d.2 hs with
      | none => simp [signPairCountRun,geom,step] at run
      | some next =>
        cases tail : signPairCountRun rs cs bs with
        | none => simp [signPairCountRun,geom,tail] at run
        | some prev =>
          have eq : signPairCountStep rs hs cs d (signPairStates next) prev=out := by
            simpa [signPairCountRun,geom,step,tail] using run
          rw [← eq]
          have le := sign_pair_step_mass rs hs cs d (signPairStates next) prev (List.nodup_dedup _)
          exact le.trans (by simpa [pow_succ,Nat.mul_comm] using Nat.mul_le_mul_left 4 (ih tail))

#print axioms sign_pair_step_mass
#print axioms sign_pair_count_run_mass

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
