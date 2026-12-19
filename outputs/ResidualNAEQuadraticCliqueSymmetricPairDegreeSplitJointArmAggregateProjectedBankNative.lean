import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateProjectedBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Ns := encList N
private abbrev F := encPair Ns I
private abbrev Fs := encList F
private abbrev G := encPair F Fs

abbrev encCliqueProjection := encPair Ns (encPair U I)
abbrev encCliqueProjectionBank := encList encCliqueProjection

private abbrev P := encCliqueProjection
private abbrev Ps := encCliqueProjectionBank
private abbrev X := encPair P Ns

theorem clique_project_factor_poly :
    ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>cliqueProjectFactor p.1 p.2) G P := by
  let count := (length_list N).comp clique_private_poly
  exact clique_shared_poly.prod (count.prod (fst F Fs).snd')

attribute [local irreducible] cliqueProjectFactor

theorem clique_project_bank_poly : ComputableInPolyTime cliqueProjectBank Fs Ps := by
  have emit : ComputableInPolyTime (fun p : CliqueBank×CliqueFactor=>cliqueProjectFactor p.2 (p.1.erase p.2))
      (encPair Fs F) P := clique_project_factor_poly.comp ((snd Fs F).prod clique_erase_poly)
  exact mapWithInput (f:=fun bs b=>cliqueProjectFactor b (bs.erase b)) (id' (encIn:=Fs)) emit

theorem clique_projected_size_poly : ComputableInPolyTime cliqueProjectedSize P U :=
  unary_add' ((length_list N).comp (fst Ns (encPair U I))) (snd Ns (encPair U I)).fst'

theorem clique_projected_count_poly :
    ComputableInPolyTime (fun p : CliqueProjection×List Nat=>cliqueProjectedCount p.1 p.2.contains) X U := by
  let proj := fst P Ns
  let names := proj.fst'
  let env := fst X N
  let test := contains env.snd' (snd X N)
  let kept := filterWithInput (test:=fun (p : CliqueProjection×List Nat) v=>p.2.contains v) names test
  let low := (length_list N).comp kept
  let high := unary_add' low proj.snd'.fst'
  let half := unary_div' (clique_projected_size_poly.comp proj) (const 2)
  refine (unary_min' high (unary_max' half low)).of_enc_eq ?_
  intro p
  have eq : p.2.contains=(fun v=>decide (v∈p.2)) := by funext v; simp
  simp [cliqueProjectedCount,cliqueClampCount,List.countP_eq_length_filter,Function.comp_apply,eq]

theorem clique_count_score_poly :
    ComputableInPolyTime (fun p : Nat×Nat×Int=>cliqueCountScore p.1 p.2.1 p.2.2)
      (encPair U (encPair U I)) I := by
  let size := intBin_natCast.comp (unary_to_binary.comp (fst U (encPair U I)))
  let count := intBin_natCast.comp (unary_to_binary.comp (snd U (encPair U I)).fst')
  let d := intBin_sub' (intBin_mul' (const 2) count) size
  unfold cliqueCountScore
  simp only [pow_two]
  exact intBin_mul' (snd U (encPair U I)).snd' (intBin_sub' (intBin_mul' d d) size)

attribute [local irreducible] cliqueProjectedSize cliqueProjectedCount

theorem clique_projected_score_poly :
    ComputableInPolyTime (fun p : CliqueProjection×List Nat=>cliqueProjectedScore p.1 p.2.contains) X I := by
  let p := fst P Ns
  let size := clique_projected_size_poly.comp p
  exact clique_count_score_poly.comp (size.prod (clique_projected_count_poly.prod p.snd'.snd'))

attribute [local irreducible] cliqueProjectedScore

theorem clique_projection_bank_score_poly :
    ComputableInPolyTime (fun p : CliqueProjectionBank×List Nat=>cliqueProjectionBankScore p.1 p.2.contains)
      (encPair Ps Ns) I := by
  let X := encPair Ps Ns
  have item : ComputableInPolyTime (fun p : (CliqueProjectionBank×List Nat)×CliqueProjection=>
      cliqueProjectedScore p.2 p.1.2.contains) (encPair X P) I :=
    clique_projected_score_poly.comp ((snd X P).prod (fst X P).snd')
  let scores := mapWithInput (f:=fun (p : CliqueProjectionBank×List Nat) q=>
    cliqueProjectedScore q p.2.contains) (fst Ps Ns) item
  exact intBin_sum.comp scores

#print axioms clique_project_factor_poly
#print axioms clique_project_bank_poly
#print axioms clique_projected_score_poly
#print axioms clique_projection_bank_score_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

