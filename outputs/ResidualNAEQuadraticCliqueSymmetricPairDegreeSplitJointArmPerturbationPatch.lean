import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPerturbationProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem perturb_cross_identity (rs : Ramps) (r u : Nat) (d : GridRow) (rows : GridRows)
    (each : ∀ e∈rows,
      (r:Int)*(patchPairValue rs (perturbRow d).2 (perturbRow e).2-patchPairValue rs d.2.1 e.2.1)=
        d.2.2*perturbDerivative rs r e+e.2.2*perturbDerivative rs r d)
    (s : Nat→Int) :
    (r:Int)*(patchCrossCost rs (perturbRow d) (perturbedRows rows) s-
      patchCrossCost rs (d.1,d.2.1) (gridCoarse rows) s)=
      d.2.2*s d.1*derivativeField rs (u,(r:Int)) (gridCoarse rows) s+
      perturbDerivative rs r d*s d.1*fieldRows (gridFine rows) s := by
  induction rows with
  | nil => simp [perturbedRows,gridCoarse,gridFine,patchCrossCost,derivativeField,derivativeRows,fieldRows]
  | cons e rows ih =>
    have head := each e List.mem_cons_self
    have tail := ih (fun q h=>each q (List.mem_cons_of_mem _ h))
    simp only [perturbedRows,gridCoarse,gridFine,patchCrossCost,derivativeField,derivativeRows,
      fieldRows,List.map_cons,List.sum_cons,perturbRow,perturbDerivative] at head tail ⊢
    linear_combination head*s d.1*s e.1+tail

theorem perturb_patch_algebra (rs : Ramps) (r u : Nat) (rows : GridRows)
    (unique : (rows.map Prod.fst).Nodup)
    (single : ∀ d∈rows,
      (r:Int)*(signedProfile rs (perturbRow d).2-signedProfile rs d.2.1)=d.2.2*perturbDerivative rs r d)
    (pair : ∀ d∈rows,∀ e∈rows,d.1≠e.1→
      (r:Int)*(patchPairValue rs (perturbRow d).2 (perturbRow e).2-patchPairValue rs d.2.1 e.2.1)=
        d.2.2*perturbDerivative rs r e+e.2.2*perturbDerivative rs r d)
    (s : Nat→Int) :
    (r:Int)*(energy (sampledPatch rs (perturbedRows rows)) s-energy (sampledPatch rs (gridCoarse rows)) s)=
      fieldRows (gridFine rows) s*derivativeField rs (u,(r:Int)) (gridCoarse rows) s := by
  induction rows with
  | nil => simp [perturbedRows,gridCoarse,gridFine,sampledPatch,energy,fieldRows,derivativeField,derivativeRows,
      CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails]
  | cons d rows ih =>
    have nd := List.nodup_cons.mp unique
    have diag := single d List.mem_cons_self
    have away (e : GridRow) (he : e∈rows) : d.1≠e.1 := by
      intro eq
      exact nd.1 (eq.symm ▸ List.mem_map_of_mem he)
    have cross := perturb_cross_identity rs r u d rows
      (fun e he=>pair d List.mem_cons_self e (List.mem_cons_of_mem _ he) (away e he)) s
    have rest := ih nd.2 (fun e he=>single e (List.mem_cons_of_mem _ he))
      (fun a ha b hb neq=>pair a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) neq)
    change (r:Int)*(energy (sampledPatch rs (perturbRow d::perturbedRows rows)) s-
      energy (sampledPatch rs ((d.1,d.2.1)::gridCoarse rows)) s)=_
    rw [sampled_patch_cons,sampled_patch_cons]
    simp only [perturbedRows,gridCoarse,gridFine,derivativeField,derivativeRows,fieldRows,
      List.map_cons,List.sum_cons,perturbRow,perturbDerivative] at diag cross rest ⊢
    linear_combination diag*(s d.1)^2+cross+rest

theorem perturb_patch_identity {rs : Ramps} {rows : GridRows} {u r : Nat}
    (unique : (rows.map Prod.fst).Nodup) (radius : baseRadius (gridFine rows)≤r)
    (zero : signedProfile rs (r:Int)=0) (head : HeadFits rs (u,(r:Int)) (gridCoarse rows))
    (s : Nat→Int) :
    (r:Int)*(energy (sampledPatch rs (perturbedRows rows)) s-energy (sampledPatch rs (gridCoarse rows)) s)=
      fieldRows (gridFine rows) s*derivativeField rs (u,(r:Int)) (gridCoarse rows) s :=
  perturb_patch_algebra rs r u rows unique
    (fun _ h=>perturb_single_coefficient unique radius zero head h)
    (fun _ hd _ he ne=>perturb_pair_coefficient unique radius zero head hd he ne) s

theorem perturb_sample_fit_exact {rs : Ramps} {rows : GridRows} {u r : Nat}
    (unique : (rows.map Prod.fst).Nodup) (positive : 0<r)
    (radius : baseRadius (gridFine rows)≤r) (zero : signedProfile rs (r:Int)=0)
    (head : HeadFits rs (u,(r:Int)) (gridCoarse rows)) :
    SampleFits rs (perturbedRows rows)↔SampleFits rs (gridCoarse rows) := by
  have nz : (r:Int)≠0 := by exact_mod_cast (Nat.ne_of_gt positive)
  constructor
  · intro fit s valid
    have profile := perturb_profile_identity radius zero head s valid
    have energyEq := perturb_patch_identity unique radius zero head s
    rw [fit s valid] at energyEq
    apply mul_left_cancel₀ nz
    linarith only [profile,energyEq]
  · intro fit s valid
    have profile := perturb_profile_identity radius zero head s valid
    have energyEq := perturb_patch_identity unique radius zero head s
    rw [fit s valid] at energyEq
    apply mul_left_cancel₀ nz
    linarith only [profile,energyEq]

theorem perturb_radius_zero_rows {rows : GridRows} (zero : baseRadius (gridFine rows)=0) :
    perturbedRows rows=gridCoarse rows := by
  unfold perturbedRows gridCoarse
  apply List.map_congr_left
  intro d mem
  have bound := row_weight_bound (gridFine rows) (List.mem_map_of_mem mem : (d.1,d.2.2)∈gridFine rows)
  have eq : d.2.2=0 := by omega
  simp [perturbRow,eq]

#print axioms perturb_cross_identity
#print axioms perturb_patch_identity
#print axioms perturb_sample_fit_exact
#print axioms perturb_radius_zero_rows

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
