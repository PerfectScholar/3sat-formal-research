import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregatePeelWith

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Ws := encList encCoupling
private abbrev E := encEnergy
private abbrev F := encPair (encList N) I
private abbrev Fs := encList F
private abbrev O := encOption B
private abbrev G := encPair F Fs

theorem clique_peel_choice_with_poly {guard : CliquePeelGuard}
    (time : ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>guard p.1 p.2) G B) :
    ComputableInPolyTime (cliquePeelChoiceWith guard) Fs (encOption F) := by
  let test := time.comp ((snd Fs F).prod clique_erase_poly)
  exact findWithInput (test:=fun (bs : CliqueBank) b=>guard b (bs.erase b))
    (id' (encIn:=Fs)) test

attribute [local irreducible] cliquePeelChoiceWith

theorem clique_peel_step_with_poly {guard : CliquePeelGuard}
    (time : ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>guard p.1 p.2) G B) :
    ComputableInPolyTime (cliquePeelStepWith guard) Fs Fs :=
  optionElimWithInput (body:=fun (bs : CliqueBank) b=>bs.erase b)
    (clique_peel_choice_with_poly time) id' clique_erase_poly

attribute [local irreducible] cliquePeelStepWith

theorem clique_peel_run_with_poly {guard : CliquePeelGuard}
    (time : ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>guard p.1 p.2) G B) :
    ComputableInPolyTime (cliquePeelRunWith guard) Fs Fs :=
  iterate (length_list F) (id' (encIn:=Fs)) (clique_peel_step_with_poly time) PolyBounded.self
    (fun bs k _=>length_encList_sublist F (clique_peel_iterate_with_sublist guard bs k))

attribute [local irreducible] cliquePeelRunWith cliqueBankValid cliqueBankFloor cliqueBankDecision

theorem clique_peeled_decision_with_poly {guard : CliquePeelGuard}
    (time : ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>guard p.1 p.2) G B) :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliquePeeledDecisionWith guard p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let bs := original.fst'
  let t := original.snd'
  let rs := snd X Fs
  let delta := intBin_sub' (clique_bank_floor_poly.comp bs) (clique_bank_floor_poly.comp rs)
  let target := intBin_sub' t delta
  let solve := clique_bank_decision_poly.comp (rs.prod target)
  let proceed := solve.comp ((id' (encIn:=X)).prod ((clique_peel_run_with_poly time).comp (fst Fs I)))
  let valid := clique_bank_valid_poly.comp (fst Fs I)
  refine (valid.ite proceed (const none)).of_enc_eq ?_
  intro p
  cases h : cliqueBankValid p.1 <;> simp [cliquePeeledDecisionWith,h,Function.comp_apply]

attribute [local irreducible] cliquePeeledDecisionWith cliqueBankCheck discoverCliqueBank

theorem aggregate_peeled_decide_with_poly {guard : CliquePeelGuard}
    (time : ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>guard p.1 p.2) G B) :
    ComputableInPolyTime (aggregatePeeledDecideWith guard) E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := (clique_peeled_decision_with_poly time).comp (bs.prod e.fst')
  let body := clique_bank_check_poly.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I Ws)))).comp Recover.normalize_poly

theorem sharp_aggregate_decide_poly : ComputableInPolyTime sharpAggregateDecide E O :=
  aggregate_peeled_decide_with_poly clique_sharp_can_peel_poly

#print axioms clique_peel_run_with_poly
#print axioms clique_peeled_decision_with_poly
#print axioms sharp_aggregate_decide_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

