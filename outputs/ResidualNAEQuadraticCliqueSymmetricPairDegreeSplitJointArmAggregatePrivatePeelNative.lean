import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregatePrivatePeel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Ns := encList N
private abbrev Ws := encList encCoupling
private abbrev E := encEnergy
private abbrev F := encPair Ns I
private abbrev Fs := encList F
private abbrev O := encOption B
private abbrev G := encPair F Fs

theorem clique_bank_names_poly : ComputableInPolyTime cliqueBankNames Fs Ns := by
  have emit : ComputableInPolyTime (fun p : CliqueBank×CliqueFactor=>p.2.1) (encPair Fs F) Ns := (snd Fs F).fst'
  exact flatMapWithInput (f:=fun (_ : CliqueBank) b=>b.1) (id' (encIn:=Fs)) emit

theorem clique_shared_poly :
    ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>cliqueShared p.1 p.2) G Ns := by
  let ns := clique_bank_names_poly.comp (fst G N).snd'
  let test := contains ns (snd G N)
  exact filterWithInput (test:=fun (p : CliqueFactor×CliqueBank) v=>(cliqueBankNames p.2).contains v)
    (fst F Fs).fst' test

theorem clique_private_poly :
    ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>cliquePrivate p.1 p.2) G Ns := by
  let ns := clique_bank_names_poly.comp (fst G N).snd'
  let test := bool_not.comp (contains ns (snd G N))
  exact filterWithInput (test:=fun (p : CliqueFactor×CliqueBank) v=> !(cliqueBankNames p.2).contains v)
    (fst F Fs).fst' test

attribute [local irreducible] cliqueShared cliquePrivate

theorem clique_can_peel_poly :
    ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>cliqueCanPeel p.1 p.2) G B :=
  unary_le' ((length_list N).comp clique_shared_poly) ((length_list N).comp clique_private_poly)

theorem clique_erase_poly :
    ComputableInPolyTime (fun p : CliqueBank×CliqueFactor=>p.1.erase p.2) (encPair Fs F) Fs := by
  let X := encPair Fs F
  let J := encPair F U
  let env := fst X J
  let loc := snd X J
  have indices := (zipIdx F).comp (fst Fs F)
  have found := findWithInput (test:=fun (p : CliqueBank×CliqueFactor) q=>q.1==p.2)
    indices (beq loc.fst' env.snd')
  have rest := listAppend' (listTakeWithInput env.fst' loc.snd')
    (listDropWithInput env.fst' (unary_add' loc.snd' (const 1)))
  refine (optionElimWithInput (body:=fun p q=>p.1.take q.2++p.1.drop (q.2+1))
    found (fst Fs F) rest).of_enc_eq ?_
  intro p
  simp only [Function.comp_def]
  rw [List.erase_eq_eraseIdx,List.idxOf?,List.findIdx?_eq_fst_find?_zipIdx]
  cases p.1.zipIdx.find? (fun q=>q.1==p.2) with
  | none => rfl
  | some loc => simp only [Option.elim_some,Option.map_some,List.eraseIdx_eq_take_drop_succ]

attribute [local irreducible] cliqueCanPeel

theorem clique_peel_choice_poly : ComputableInPolyTime cliquePeelChoice Fs (encOption F) := by
  let test := clique_can_peel_poly.comp ((snd Fs F).prod clique_erase_poly)
  exact findWithInput (test:=fun (bs : CliqueBank) b=>cliqueCanPeel b (bs.erase b))
    (id' (encIn:=Fs)) test

attribute [local irreducible] cliquePeelChoice

theorem clique_peel_step_poly : ComputableInPolyTime cliquePeelStep Fs Fs :=
  optionElimWithInput (body:=fun (bs : CliqueBank) b=>bs.erase b)
    clique_peel_choice_poly id' clique_erase_poly

attribute [local irreducible] cliquePeelStep

theorem clique_peel_run_poly : ComputableInPolyTime cliquePeelRun Fs Fs :=
  iterate (length_list F) (id' (encIn:=Fs)) clique_peel_step_poly PolyBounded.self
    (fun bs k _=>length_encList_sublist F (clique_peel_iterate_sublist bs k))

attribute [local irreducible] cliquePeelRun cliqueBankValid cliqueBankFloor cliqueBankDecision

theorem clique_peeled_decision_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliquePeeledDecision p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let Y := encPair X Fs
  let original := fst X Fs
  let bs := original.fst'
  let t := original.snd'
  let rs := snd X Fs
  let delta := intBin_sub' (clique_bank_floor_poly.comp bs) (clique_bank_floor_poly.comp rs)
  let target := intBin_sub' t delta
  let solve := clique_bank_decision_poly.comp (rs.prod target)
  let proceed := solve.comp ((id' (encIn:=X)).prod (clique_peel_run_poly.comp (fst Fs I)))
  let valid := clique_bank_valid_poly.comp (fst Fs I)
  refine (valid.ite proceed (const none)).of_enc_eq ?_
  intro p
  cases h : cliqueBankValid p.1 <;> simp [cliquePeeledDecision,h,Function.comp_apply]

attribute [local irreducible] cliquePeeledDecision cliqueBankCheck discoverCliqueBank

theorem aggregate_peeled_decide_poly : ComputableInPolyTime aggregatePeeledDecide E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := clique_peeled_decision_poly.comp (bs.prod e.fst')
  let body := clique_bank_check_poly.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I Ws)))).comp Recover.normalize_poly

#print axioms clique_can_peel_poly
#print axioms clique_peel_choice_poly
#print axioms clique_peel_run_poly
#print axioms clique_peeled_decision_poly
#print axioms aggregate_peeled_decide_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

